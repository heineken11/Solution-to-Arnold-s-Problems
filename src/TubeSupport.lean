import GeneralTubeGeometry
import Mathlib.Tactic.LinearCombination

/-! Exact support of the real hyperplanes cutting the interior of a spherical tube. -/
noncomputable section
namespace Arnold1987.AllDims
open Set
open scoped RealInnerProductSpace
variable {h d : ℕ}

def Cross (e p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c : ℝ) : Prop :=
  ∃ w ∈ interior (tubeAll h d e), p*w.1.1 + ⟪q,w.1.2⟫ + ⟪b,w.2⟫ = c

private lemma unit_axis (p : ℝ) (q : Transverse (h+1)) (A : ℝ) (hA : A^2 = p^2 + ‖q‖^2) :
    ∃ (x : ℝ) (y : Transverse (h+1)), x^2+‖y‖^2=1 ∧ p*x+⟪q,y⟫ = A := by
  by_cases ha : A = 0
  · have hp : p = 0 := by nlinarith [sq_nonneg ‖q‖]
    exact ⟨1,0,by simp, by simp [hp,ha]⟩
  refine ⟨p/A, A⁻¹ • q, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
    field_simp
    linarith
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    linarith

private lemma support_point (p : ℝ) (q : Transverse (h+1)) (b : Transverse d)
    (hw : 0 < normAll p q b) {δ : ℝ} (hd : 0 < δ) :
    ∃ w ∈ tubeAll h d δ, p*w.1.1 + ⟪q,w.1.2⟫ + ⟪b,w.2⟫ =
      Real.sqrt (p^2 + ‖q‖^2) + δ*normAll p q b := by
  let A := Real.sqrt (p^2 + ‖q‖^2)
  let N := normAll p q b
  have hn : 0 < N := hw
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hA : A^2 = p^2 + ‖q‖^2 := Real.sq_sqrt (by positivity)
  have hN : A^2 + ‖b‖^2 = N^2 := by rw [hA]; exact (Real.sq_sqrt (by positivity)).symm
  obtain ⟨x,y,hu,hp⟩ := unit_axis p q A hA
  let s := δ/N
  let r := 1+s*A
  have hr : 0 < r := by unfold r s; positivity
  refine ⟨((r*x,r • y),s • b), ?_, ?_⟩
  · change (Real.sqrt ((r*x)^2 + ‖r • y‖^2) - 1)^2 + ‖s • b‖^2 ≤ δ^2
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_pow,sq_abs]
    rw [show r^2*x^2 + r^2*‖y‖^2 = r^2 by linear_combination r^2*hu,Real.sqrt_sq hr.le]
    apply le_of_eq
    dsimp only [r, s]
    field_simp
    linear_combination δ^2*hN
  · change p*(r*x)+⟪q,r • y⟫+⟪b,s • b⟫ = A+δ*N
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      show p*(r*x)+r*⟪q,y⟫ = r*A by linear_combination r*hp]
    dsimp only [r, s]
    field_simp
    linear_combination δ*hN

private lemma scalar_cauchy (a b u v : ℝ) : a*u+b*v ≤
    Real.sqrt (a^2+b^2) * Real.sqrt (u^2+v^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (a*v-b*u)]

private lemma support_bound (p : ℝ) (q : Transverse (h+1)) (b : Transverse d)
    (hw : 0 < normAll p q b) {e : ℝ} (he : 0 < e) (w : XY h d)
    (hi : (Real.sqrt (w.1.1^2+‖w.1.2‖^2)-1)^2+‖w.2‖^2 < e^2) :
    |p*w.1.1 + ⟪q,w.1.2⟫ + ⟪b,w.2⟫| < Real.sqrt (p^2+‖q‖^2) + e*normAll p q b := by
  let A := Real.sqrt (p^2+‖q‖^2)
  let R := Real.sqrt (w.1.1^2+‖w.1.2‖^2)
  have h1 : |p*w.1.1 + ⟪q,w.1.2⟫| ≤ A * R := by
    refine (abs_add_le _ _).trans ?_
    have hh := scalar_cauchy |p| ‖q‖ |w.1.1| ‖w.1.2‖
    rw [sq_abs, sq_abs, ← abs_mul] at hh
    exact (add_le_add le_rfl (abs_real_inner_le_norm _ _)).trans hh
  have h2 := scalar_cauchy A ‖b‖ (R-1) ‖w.2‖
  rw [show A^2 = p^2+‖q‖^2 from Real.sq_sqrt (by positivity)] at h2
  have h3 : Real.sqrt ((R-1)^2+‖w.2‖^2) < e := (Real.sqrt_lt (by positivity) he.le).mpr hi
  have h4 : A*(R-1)+‖b‖*‖w.2‖ < normAll p q b * e :=
    lt_of_le_of_lt h2 (mul_lt_mul_of_pos_left h3 hw)
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add h1 (abs_real_inner_le_norm _ _))) ?_
  change A * R + ‖b‖ * ‖w.2‖ < A + e * normAll p q b
  linarith



private lemma mem_interior_tube {e : ℝ} (he : 0 < e) (he1 : e < 1) (w : XY h d) :
    w ∈ interior (tubeAll h d e) ↔
      (Real.sqrt (w.1.1^2+‖w.1.2‖^2)-1)^2+‖w.2‖^2 < e^2 := by
  constructor
  · intro hi
    have hm : w ∈ tubeAll h d e := interior_subset hi
    refine lt_of_le_of_ne hm ?_
    intro hq
    have hb := (All.mem_tube_boundary h d he he1 w).mpr hq
    exact hb.2 hi
  · let U := {z : XY h d |
      (Real.sqrt (z.1.1^2+‖z.1.2‖^2)-1)^2+‖z.2‖^2 < e^2}
    have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hs : U ⊆ tubeAll h d e := by
      intro z hz
      exact (show (Real.sqrt (z.1.1^2+‖z.1.2‖^2)-1)^2+‖z.2‖^2 < e^2 from hz).le
    exact fun hi => interior_maximal hs hu hi

/-- A hyperplane meets the interior exactly at the offsets strictly
between the two support values. -/
theorem support_iff {h d : ℕ} (hd : 0 < d) {e : ℝ} (he : 0<e) (he1 : e<1)
    (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c : ℝ) (hw : 0 < normAll p q b) :
    Cross e p q b c ↔ -(e+aAll p q b) < c/normAll p q b ∧ c/normAll p q b < e+aAll p q b := by
  rw [← abs_lt,abs_div,abs_of_pos hw,div_lt_iff₀ hw,aAll,add_mul,div_mul_cancel₀ _ hw.ne',
    add_comm (e * normAll p q b)]
  constructor
  · rintro ⟨w,hi,rfl⟩
    exact support_bound p q b hw he w ((mem_interior_tube he he1 w).mp hi)
  intro hval
  have hh : max 0 ((|c| - Real.sqrt (p^2+‖q‖^2))/normAll p q b) < e :=
    max_lt he ((div_lt_iff₀ hw).mpr (by linarith))
  obtain ⟨δ,h0,hδ⟩ := exists_between hh
  have hd0 := lt_of_le_of_lt (le_max_left _ _) h0
  obtain ⟨w, hw₁, hw₂⟩ := support_point p q b hw hd0
  let F : XY h d → ℝ := fun x => p*x.1.1 + ⟪q,x.1.2⟫ + ⟪b,x.2⟫
  have hf : Continuous F := by unfold F; fun_prop
  have hneg : -w ∈ tubeAll h d δ := by simpa [tubeAll] using hw₁
  have hwneg : F (-w) = -F w := by simp [F]; ring
  have hbound : |c| < F w := by
    have H := (div_lt_iff₀ hw).mp (lt_of_le_of_lt (le_max_right _ _) h0)
    unfold F
    rw [hw₂]
    linarith
  have hp := (All.tube_geometry h d hd hd0 (hδ.trans he1)).path.isConnected.isPreconnected
  obtain ⟨u,hu,hu'⟩ := hp.intermediate_value hneg hw₁ hf.continuousOn
    (show c ∈ Icc (F (-w)) (F w) by rw [hwneg]; exact abs_le.mp hbound.le)
  exact ⟨u, (mem_interior_tube he he1 u).mpr
    (lt_of_le_of_lt (show (Real.sqrt (u.1.1^2+‖u.1.2‖^2)-1)^2+‖u.2‖^2 ≤ δ^2 from hu)
      (by nlinarith)), hu'⟩

#print axioms support_iff
end Arnold1987.AllDims


