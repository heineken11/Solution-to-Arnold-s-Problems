import TubeDiskSquare

/-! Exact formula when the hyperplane normal is orthogonal to the core subspace. -/
noncomputable section
namespace Arnold1987.Orthogonal
open MeasureTheory Set MvPolynomial
variable {e : ℝ}

def axial (e t : ℝ) (w : D3) :=
  if sq3 w ≤ e^2 ∧ w.2.1 ≤ t then (1+w.1)^2 else 0

def swapped (e t : ℝ) (w : D3) :=
  if sq3 w ≤ e^2 ∧ w.1 ≤ t then (1+w.2.1)^2 else 0

lemma axial_integrable (he : 0 < e) (t : ℝ) : Integrable (axial e t) := by
  apply ind_integrable (fun w : D3 => sq3 w ≤ e^2 ∧ w.2.1 ≤ t) (fun w => (1+w.1)^2) e
  · rw [Set.setOf_and]
    unfold sq3
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  · exact fun w h => sq3_le_norm w _ he.le h.1
  · fun_prop

lemma swapped_integrable (he : 0 < e) (t : ℝ) : Integrable (swapped e t) := by
  apply ind_integrable (fun w : D3 => sq3 w ≤ e^2 ∧ w.1 ≤ t) (fun w => (1+w.2.1)^2) e
  · rw [Set.setOf_and]
    unfold sq3
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  · exact fun w h => sq3_le_norm w _ he.le h.1
  · fun_prop

lemma layer_axial (he : 0 < e) (he1 : e < 1) (t : ℝ) (y : D2) (u : ℝ) :
    (∫ v : ℝ, layer e 0 (t + (-1)*y.1) (sq2 y) (v,1+u)) = 4*Real.pi*axial e t (u,y) := by
  have hh : (1+u-1)^2+sq2 y = sq3 (u,y) := by unfold sq2 sq3; dsimp; ring
  have hc : 0 ≤ t + (-1)*y.1 ↔ y.1 ≤ t := by constructor <;> intro <;> linarith
  by_cases h : sq3 (u,y) ≤ e^2 ∧ y.1 ≤ t
  · have hr : 0 ≤ 1+u := by
      have hh' : u^2 + sq2 y ≤ e^2 := by rw [← hh] at h; simpa using h.1
      linarith [(abs_le.mp (bound2 u e he.le (by linarith [s2_pos y]))).1]
    have heq : (fun v : ℝ => layer e 0 (t + (-1)*y.1) (sq2 y) (v,1+u)) =
        (Icc (-(1+u)) (1+u)).indicator (fun _ => 2*Real.pi*(1+u)) := by
      funext v
      simp only [layer,hh,zero_mul,hc,h.1,h.2,and_true,abs_le,indicator,mem_Icc]
    rw [heq,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
      smul_eq_mul,sub_neg_eq_add,axial,if_pos h]
    rw [max_eq_left (by linarith : 0 ≤ 1+u+(1+u))]
    ring
  · simp only [layer,hh,zero_mul,hc,h,and_false,if_false,integral_zero,axial,mul_zero]

lemma fiber_axial (he : 0 < e) (he1 : e < 1) (t : ℝ) (y : D2) :
    (∫ x : D3, fiber e 0 (t+(-1)*y.1) (sq2 y) x) =
    ∫ u : ℝ, 4*Real.pi*axial e t (u,y) := by
  let d := t+(-1)*y.1
  let c := sq2 y
  calc
    _ = ∫ v : ℝ, ∫ z : D2, fiber e 0 d c (v,z) :=
      integral_prod _ (fiber_integrable he 0 d c (s2_pos y))
    _ = ∫ v : ℝ, ∫ r : ℝ, layer e 0 d c (v,r) :=
      integral_congr_ae (Filter.Eventually.of_forall (fiber_to_layer e 0 d c))
    _ = ∫ r : ℝ, ∫ v : ℝ, layer e 0 d c (v,r) := by
      exact (integral_prod (layer e 0 d c) (layer_integrable he 0 d c (s2_pos y))).symm.trans
        (integral_prod_symm (layer e 0 d c) (layer_integrable he 0 d c (s2_pos y)))
    _ = ∫ u : ℝ, ∫ v : ℝ, layer e 0 d c (v,1+u) :=
      (integral_add_left_eq_self (fun r : ℝ => ∫ v : ℝ, layer e 0 d c (v,r)) 1).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (layer_axial he he1 t y))

def clip (e t : ℝ) := min e (max (-e) t)
def sectionDensity (e s : ℝ) := (e^2-s^2)*(1+(e^2-s^2)/4)

lemma disk_slice (he : 0 < e) (t s : ℝ) :
    (∫ y : D2, swapped e t (s,y)) =
      Real.pi * (Icc (-e) (clip e t)).indicator (sectionDensity e) s := by
  have hs : ∀ y : D2, sq3 (s,y) ≤ e^2 ↔ sq2 y ≤ e^2-s^2 := by
    intro y
    simp only [sq2,sq3]
    constructor <;> intro <;> linarith
  have hz : sectionDensity e (-e) = 0 := by simp [sectionDensity]
  by_cases hc : 0 ≤ e^2-s^2
  · obtain ⟨hl,hu⟩ := abs_le.mp (bound2 s e he.le (by linarith))
    by_cases ht : s ≤ t
    · have hmem : s ∈ Icc (-e) (clip e t) := ⟨hl,le_min hu (le_max_of_le_right ht)⟩
      rw [indicator_of_mem hmem]
      simp only [swapped,hs,ht,and_true,sectionDensity]
      exact disk_weight hc
    · simp only [swapped,ht,and_false,if_false,integral_zero]
      by_cases hm : s ∈ Icc (-e) (clip e t)
      · have : s = -e := le_antisymm
          ((le_max_iff.mp (le_min_iff.mp hm.2).2).resolve_right ht) hl
        rw [indicator_of_mem hm,this,hz,mul_zero]
      · rw [indicator_of_notMem hm,mul_zero]
  · have hn : ∀ y : D2, ¬ sq2 y ≤ e^2-s^2 := fun y h => hc ((s2_pos y).trans h)
    have hmem : s ∉ Icc (-e) (clip e t) := by
      intro hm
      have hu := (le_min_iff.mp hm.2).1
      apply hc
      nlinarith [mul_nonneg (show 0 ≤ e-s by linarith) (show 0 ≤ e+s by linarith [hm.1])]
    rw [indicator_of_notMem hmem,mul_zero]
    simp only [swapped,hs,hn,false_and,if_false,integral_zero]

lemma axial_integral (he : 0 < e) (t : ℝ) :
    (∫ w, axial e t w) = Real.pi * ∫ s in (-e)..clip e t, sectionDensity e s := by
  have hs : (∫ w, axial e t w) = ∫ w, swapped e t w := by
    rw [reflect12 0 1 (by norm_num) (axial e t)]
    apply integral_congr_ae
    filter_upwards with w
    simp [axial,swapped,sq3,add_comm]
  rw [hs,Measure.volume_eq_prod ℝ D2,integral_prod _ (swapped_integrable he t)]
  simp_rw [disk_slice he]
  rw [integral_const_mul,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (show -e ≤ clip e t from le_min (by linarith : -e ≤ e) (le_max_left _ _))]

theorem volume_orthogonal (he : 0 < e) (he1 : e < 1)
    (v : Input) (hw : 0 < eval v W) (ha : normalA v = 0) :
    cutVolume e v = 4*Real.pi^2 * ∫ s in (-e)..clip e (offset v),
      (e^2-s^2)*(1+(e^2-s^2)/4) := by
  have hb : normalB v = 1 := by
    have hu := normal_unit v hw
    rw [ha] at hu
    have hb0 : 0 ≤ normalB v := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  rw [volume_to_fiber he v hw,ha,hb]
  simp_rw [fiber_axial he he1]
  rw [← integral_prod_symm (fun w => 4*Real.pi*axial e (offset v) w)
    ((axial_integrable he (offset v)).const_mul _),integral_const_mul,← Measure.volume_eq_prod ℝ D2,axial_integral he]
  unfold sectionDensity
  ring

#print axioms volume_orthogonal
end Arnold1987.Orthogonal
