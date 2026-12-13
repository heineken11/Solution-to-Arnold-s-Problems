import TubeBase
import Radial

/-! Quadrature for the projection on the first coordinate in the x-block. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric

/-- After planar polar coordinates, the remaining real parameters are
the axial coordinate v and the radius r. -/
def layer (e a d c : ℝ) (w : D2) : ℝ :=
  if |w.1| ≤ w.2 ∧ (w.2-1)^2+c ≤ e^2 ∧ a*w.1 ≤ d then 2*Real.pi*w.2 else 0

def fiber (e a d c : ℝ) (x : D3) : ℝ :=
  if (Real.sqrt (sq3 x)-1)^2+c ≤ e^2 ∧ a*x.1 ≤ d then (1:ℝ) else 0

lemma layer_integrable {e : ℝ} (he : 0 < e) (a d c : ℝ) (hc : 0 ≤ c) :
    Integrable (layer e a d c) := by
  apply ind_integrable (fun w : D2 => |w.1| ≤ w.2 ∧ (w.2-1)^2+c ≤ e^2 ∧ a*w.1 ≤ d)
    (fun w => 2*Real.pi*w.2) (1+e)
  · simp only [Set.setOf_and]
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) (by fun_prop)
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
  · rintro w ⟨hv,hr,_⟩
    have hu := bound2 (w.2-1) e he.le (by linarith)
    have hw := (abs_le.mp hu).2
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (by linarith) (by rw [abs_of_nonneg (le_trans (abs_nonneg _) hv)]; linarith)
  · fun_prop

lemma fiber_integrable {e : ℝ} (he : 0 < e) (a d c : ℝ) (hc : 0 ≤ c) :
    Integrable (fiber e a d c) := by
  apply ind_integrable (fun x : D3 => (Real.sqrt (sq3 x)-1)^2+c ≤ e^2 ∧ a*x.1 ≤ d)
    (fun _ => 1) (1+e)
  · unfold sq3
    rw [Set.setOf_and]
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
  · intro x hx
    have h := (abs_le.mp (bound2 (Real.sqrt (sq3 x)-1) e he.le
      (by linarith [hx.1]))).2
    apply sq3_le_norm _ _ (by linarith)
    rw [← Real.sq_sqrt (s3_pos x)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  · exact continuous_const

lemma latitude_length (r a d : ℝ) (hr : 0 ≤ r) (ha : 0 < a) :
    (∫ v : ℝ, if |v| ≤ r ∧ a*v ≤ d then 2*Real.pi*r else 0) =
      2*Real.pi/a * (r*max (d+a*r) 0 - r*max (d-a*r) 0) := by
  have h : (fun v : ℝ => if |v| ≤ r ∧ a*v ≤ d then 2*Real.pi*r else 0) =
      (Icc (-r) (min r (d/a))).indicator (fun _ => 2*Real.pi*r) := by
    funext v
    have equ : (|v| ≤ r ∧ a*v ≤ d) ↔ v ∈ Icc (-r) (min r (d/a)) := by
      rw [abs_le, mem_Icc, le_min_iff, le_div_iff₀ ha, mul_comm v a, and_assoc]
    simp only [Set.indicator, equ]
  rw [h, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    smul_eq_mul, sub_neg_eq_add, max_comm, clipped_length _ _ hr]
  have h₁ : max (d/a+r) 0 = max (d+a*r) 0 / a := by
    rw [← max_div_div_right ha.le, zero_div]
    congr 1
    field_simp
  have h₂ : max (d/a-r) 0 = max (d-a*r) 0 / a := by
    rw [← max_div_div_right ha.le, zero_div]
    congr 1
    field_simp
  rw [h₁,h₂]
  ring

lemma layer_to_weight {e a : ℝ} (he : 0 < e) (he1 : e < 1) (ha : 0 < a)
    (b t : ℝ) (y : D2) (w : ℝ) :
    (∫ v : ℝ, layer e a (t+b*y.1) (sq2 y) (v,1+w)) =
      2*Real.pi/a * (weight e a b t (w,y) - weight e (-a) b t (w,y)) := by
  have hh : (1+w-1)^2+sq2 y = sq3 (w,y) := by unfold sq2 sq3; dsimp; ring
  by_cases hw : sq3 (w,y) ≤ e^2
  · have hr : 0 ≤ 1+w := by
      have hh' : w^2 + sq2 y ≤ e^2 := by rw [← hh] at hw; simpa using hw
      have h := (abs_le.mp (bound2 w e he.le (by linarith [s2_pos y]))).1
      linarith
    simp only [layer, hh, hw, true_and, weight, if_true]
    rw [latitude_length _ _ _ hr ha]
    rw [show t + b*y.1 + a*(1+w) = t + a*(1+w)+b*y.1 by ring,
        show t + b*y.1 - a*(1+w) = t + -a*(1+w)+b*y.1 by ring]
  · simp only [layer, hh, hw, weight]; simp

lemma fiber_to_layer (e a d c v : ℝ) :
    (∫ z : D2, fiber e a d c (v,z)) = ∫ r : ℝ, layer e a d c (v,r) := by
  let f (r : ℝ) := if (r-1)^2+c ≤ e^2 ∧ a*v ≤ d then (1:ℝ) else 0
  have hf : Measurable f := by
    apply Measurable.ite _ measurable_const measurable_const
    rw [Set.setOf_and]
    apply MeasurableSet.inter
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact MeasurableSet.const _
  refine (radial v f hf).trans ?_
  apply integral_congr_ae
  filter_upwards with r
  simp only [f, layer]
  split_ifs <;> simp_all

lemma fiber_to_weight {e a : ℝ} (he : 0 < e) (he1 : e < 1) (ha : 0 < a)
    (b t : ℝ) (y : D2) :
    (∫ x : D3, fiber e a (t+b*y.1) (sq2 y) x) =
    ∫ w : ℝ, 2*Real.pi/a * (weight e a b t (w,y) - weight e (-a) b t (w,y)) := by
  let d := t+b*y.1
  let c := sq2 y
  calc
    _ = ∫ v : ℝ, ∫ z : D2, fiber e a d c (v,z) :=
      integral_prod _ (fiber_integrable he a d c (s2_pos y))
    _ = ∫ v : ℝ, ∫ r : ℝ, layer e a d c (v,r) := by
      exact integral_congr_ae (Filter.Eventually.of_forall (fiber_to_layer e a d c))
    _ = ∫ r : ℝ, ∫ v : ℝ, layer e a d c (v,r) := by
      exact (integral_prod (layer e a d c) (layer_integrable he a d c (s2_pos y))).symm.trans
        (integral_prod_symm (layer e a d c) (layer_integrable he a d c (s2_pos y)))
    _ = ∫ w : ℝ, ∫ v : ℝ, layer e a d c (v,1+w) :=
      (integral_add_left_eq_self (fun r : ℝ => ∫ v : ℝ, layer e a d c (v,r)) 1).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (layer_to_weight he he1 ha b t y))

#print axioms fiber_to_weight
end Arnold1987
