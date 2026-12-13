import GeneralTubeBase
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Moments of arbitrary linear forms on transverse balls in even dimension. -/
noncomputable section
namespace Arnold1987.Higher
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {d : ℕ}

def tmoment (b : Transverse d) (c : ℝ) (j : ℕ) : ℝ :=
  ∫ y : Transverse d, if ‖y‖^2 ≤ c then ⟪b,y⟫ ^ j else 0

def unitCoeff (hd : 0 < d) (i : ℕ) : ℝ :=
  tmoment (d := d) (EuclideanSpace.single (⟨0, by omega⟩ : Fin (2*d)) (1:ℝ)) 1 (2*i)

lemma tmoment_odd (b : Transverse d) (c : ℝ) {j : ℕ} (hj : Odd j) :
    tmoment b c j = 0 := by
  let g := fun y : Transverse d => if ‖y‖^2 ≤ c then ⟪b,y⟫ ^ j else 0
  have h : tmoment b c j = -tmoment b c j := by
    change (∫ y, g y) = -(∫ y, g y)
    rw [← integral_neg, ← integral_neg_eq_self g volume]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : ‖y‖^2 ≤ c <;> simp [g, h, hj.neg_pow]
  linarith

lemma tmoment_norm (b v : Transverse d) (hv : ‖v‖ = 1) (j : ℕ) :
    tmoment b 1 j = ‖b‖ ^ j * tmoment v 1 j := by
  let w := ‖b‖ • v
  have hw : ‖b‖ = ‖w‖ := by simp [w, norm_smul, hv]
  let U := (Submodule.span ℝ ({b - w} : Set (Transverse d)))ᗮ.reflection
  have hub : U b = w := Submodule.reflection_sub hw
  let g := fun y : Transverse d => if ‖y‖^2 ≤ 1 then ⟪w,y⟫ ^ j else 0
  calc
    tmoment b 1 j = ∫ y, g (U y) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [g, ← hub, U.norm_map, U.inner_map_map]
    _ = ∫ y, g y := U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding g
    _ = _ := by
      unfold tmoment
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      by_cases h : ‖y‖^2 ≤ 1 <;> simp only [g, w, h, real_inner_smul_left, mul_pow, if_true, if_false, mul_zero]

lemma tmoment_scale (b : Transverse d) {c : ℝ} (hc : 0 < c) (i : ℕ) :
    tmoment b c (2*i) = c^(d+i) * tmoment b 1 (2*i) := by
  let R := Real.sqrt c
  have hr : 0 < R := Real.sqrt_pos.mpr hc
  have hr2 : R^2 = c := Real.sq_sqrt hc.le
  let f := fun y : Transverse d => if ‖y‖^2 ≤ 1 then ⟪b,R • y⟫ ^ (2*i) else 0
  calc
    tmoment b c (2*i) = ∫ y, f (R⁻¹ • y) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [f, smul_inv_smul₀ hr.ne', norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), mul_pow, inv_pow, hr2, inv_mul_le_iff₀ hc, mul_one]
    _ = R ^ Module.finrank ℝ (Transverse d) • ∫ y, f y :=
      Measure.integral_comp_inv_smul_of_nonneg volume f hr.le
    _ = R ^ (2*d) * (R ^ (2*i) * tmoment b 1 (2*i)) := by
      rw [smul_eq_mul, finrank_euclideanSpace_fin]
      congr 1
      unfold tmoment
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      by_cases h : ‖y‖^2 ≤ 1 <;> simp only [f, h, real_inner_smul_right, mul_pow, if_true, if_false, mul_zero]
    _ = _ := by rw [← mul_assoc, pow_mul, pow_mul, hr2, pow_add]

lemma tmoment_nonpos (hd : 0 < d) (b : Transverse d) {c : ℝ} (hc : c ≤ 0) (j : ℕ) :
    tmoment b c j = 0 := by
  haveI : Nonempty (Fin (2*d)) := ⟨⟨0, by omega⟩⟩
  have hy : ∀ᵐ y : Transverse d, y ≠ 0 := by
    rw [ae_iff]
    simp
  apply integral_eq_zero_of_ae
  filter_upwards [hy] with y hy
  exact if_neg (not_le.mpr (hc.trans_lt (sq_pos_of_pos (norm_pos_iff.mpr hy))))

lemma tmoment_even (hd : 0 < d) (b : Transverse d) {a : ℝ}
    (hab : a^2 + ‖b‖^2 = 1) (c : ℝ) (i : ℕ) :
    tmoment b c (2*i) = unitCoeff hd i * (1-a^2)^i * (max c 0)^(d+i) := by
  rcases le_or_gt c 0 with hc|hc
  · rw [tmoment_nonpos hd b hc, max_eq_right hc, zero_pow (by omega : d+i ≠ 0), mul_zero]
  let v : Transverse d := EuclideanSpace.single (⟨0, by omega⟩ : Fin (2*d)) (1:ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  rw [tmoment_scale b hc, tmoment_norm b v hv, pow_mul, show ‖b‖^2 = 1-a^2 by linarith,
      max_eq_left hc.le]
  change c^(d+i) * ((1-a^2)^i * unitCoeff hd i) = _
  ring

#print axioms tmoment_even
#print axioms tmoment_odd

end Arnold1987.Higher
