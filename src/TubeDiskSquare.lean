import TubeVolume

/-! Quadratic moments of the two-dimensional disk. -/
noncomputable section
namespace Arnold1987.Orthogonal
open MeasureTheory Set
variable {c : ℝ}

lemma disk_integrable (c : ℝ) (g : D2 → ℝ) (hg : Continuous g) :
    Integrable (fun z : D2 => if sq2 z ≤ c then g z else 0) := by
  apply ind_integrable (fun z : D2 => sq2 z ≤ c) g (Real.sqrt c)
  · unfold sq2; exact isClosed_le (by fun_prop) continuous_const
  · intro z hz
    unfold sq2 at hz
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    constructor <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;>
      linarith [sq_nonneg z.1,sq_nonneg z.2]
  · exact hg

lemma disk_radial (hc : 0 ≤ c) :
    (∫ z : D2, if sq2 z ≤ c then sq2 z else 0) = Real.pi*c^2/2 := by
  let f := fun r : ℝ => if r^2 ≤ c then r^2 else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  calc
    _ = ∫ z : D2, f (Real.sqrt (0^2+z.1^2+z.2^2)) := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [f,zero_pow (by decide : 2 ≠ 0),zero_add,
        Real.sq_sqrt (show 0 ≤ z.1^2+z.2^2 by positivity),sq2]
    _ = ∫ r in (0:ℝ)..Real.sqrt c, 2 * Real.pi * r^3 := by
      rw [radial 0 f hf,intervalIntegral.integral_of_le (Real.sqrt_nonneg c),
        ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards with r
      rw [abs_zero]
      by_cases hr : 0 ≤ r
      · simp only [if_pos hr,indicator,mem_Icc,and_iff_right hr,Real.le_sqrt hr hc]
        unfold f
        split <;> ring
      · rw [if_neg hr,indicator_of_notMem (fun h => hr h.1)]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_pow,
        show (3:ℕ)+1 = 2*2 by decide,pow_mul,Real.sq_sqrt hc]
      norm_num
      ring

lemma disk_square (hc : 0 ≤ c) :
    (∫ z : D2, if sq2 z ≤ c then z.1^2 else 0) = Real.pi*c^2/4 := by
  let f := fun z : D2 => if sq2 z ≤ c then z.1^2 else 0
  let g := fun z : D2 => if sq2 z ≤ c then z.2^2 else 0
  have hf : Integrable f := disk_integrable c _ (by fun_prop)
  have hg : Integrable g := disk_integrable c _ (by fun_prop)
  have he : (∫ z, g z) = ∫ z, f z := by
    rw [Measure.volume_eq_prod ℝ ℝ,← integral_prod_swap f]
    apply integral_congr_ae
    filter_upwards with z
    simp [f,g,sq2,add_comm]
  have hs : (∫ z, f z) + (∫ z, g z) = Real.pi*c^2/2 := by
    rw [← integral_add hf hg,← disk_radial hc]
    apply integral_congr_ae
    filter_upwards with z
    unfold f g
    split <;> simp [sq2]
  change (∫ z, f z) = _
  linarith

lemma disk_weight (hc : 0 ≤ c) :
    (∫ z : D2, if sq2 z ≤ c then (1+z.1)^2 else 0) =
      Real.pi * (c * (1+c/4)) := by
  have h := disk_integrable c (fun z => 1+2*z.1) (by fun_prop)
  have k := disk_integrable c (fun z => z.1^2) (by fun_prop)
  calc
    _ = (∫ z : D2, if sq2 z ≤ c then 1+2*z.1 else 0) +
        (∫ z : D2, if sq2 z ≤ c then z.1^2 else 0) := by
      rw [← integral_add h k]
      apply integral_congr_ae
      filter_upwards with z
      split <;> ring
    _ = _ := by
      rw [disk_square hc]
      simp only [sq2,disk_affine,max_eq_left hc]
      ring

#print axioms disk_square
#print axioms disk_weight
end Arnold1987.Orthogonal
