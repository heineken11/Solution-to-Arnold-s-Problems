import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section

open MeasureTheory Set 
open scoped ENNReal

namespace Arnold1987

/-- The sublevel disk, allowing a negative bound. -/
private def disk (c : ℝ) : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 ≤ c}

private theorem disk_closed (c : ℝ) : IsClosed (disk c) :=
  isClosed_le (by fun_prop) continuous_const

private theorem disk_compact (c : ℝ) : IsCompact (disk c) := by
  refine (isCompact_closedBall (0 : ℝ × ℝ) (Real.sqrt c)).of_isClosed_subset
    (disk_closed c) ?_
  intro z hz
  change z.1 ^ 2 + z.2 ^ 2 ≤ c at hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs]
  constructor <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

private theorem disk_volume (c : ℝ) :
    volume (disk c) = ENNReal.ofReal (Real.pi * max c 0) := by
  by_cases hc : 0 ≤ c
  · have hset : Complex.measurableEquivRealProd ⁻¹' disk c =
        Metric.closedBall (0 : ℂ) (Real.sqrt c) := by
      ext z
      simp only [mem_preimage, disk, mem_setOf_eq, Complex.measurableEquivRealProd_apply,
        Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg z) hc,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [sq]
    rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage
        (disk_closed c).measurableSet.nullMeasurableSet,
        hset, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg c),
        Real.sq_sqrt hc, max_eq_left hc, ENNReal.coe_nnreal_eq, NNReal.coe_real_pi,
        ENNReal.ofReal_mul Real.pi_pos.le, mul_comm]
  · have hset : disk c = ∅ := by
      ext z
      simp only [disk, mem_setOf_eq, notMem_empty, iff_false]
      nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    simp [hset, max_eq_right (not_le.mp hc).le]

theorem disk_area (c : ℝ) :
    (∫ z : ℝ × ℝ, if z.1^2 + z.2^2 ≤ c then (1:ℝ) else 0) = Real.pi * max c 0 := by
  calc
    _ = ∫ z : ℝ × ℝ, (disk c).indicator (1 : ℝ × ℝ → ℝ) z := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by simp [Set.indicator_apply, disk]
    _ = _ := by
      rw [integral_indicator_one (disk_closed c).measurableSet, Measure.real, disk_volume,
          ENNReal.toReal_ofReal (by positivity)]

theorem disk_affine (c p q : ℝ) :
    (∫ z : ℝ × ℝ, if z.1^2 + z.2^2 ≤ c then p+q*z.1 else 0) =
      (p * Real.pi) * max c 0 := by
  let g : ℝ × ℝ → ℝ := (disk c).indicator (fun z => q*z.1)
  have hg : Integrable g := by
    exact (ContinuousOn.integrableOn_compact (disk_compact c)
      (by fun_prop : ContinuousOn (fun z : ℝ × ℝ => q*z.1) (disk c))).integrable_indicator
      (disk_closed c).measurableSet
  have hfg : (∫ z, g z) = 0 := by
    have hgneg : (∫ z, g z) = -(∫ z, g z) := by
      rw [← integral_neg, ← integral_neg_eq_self g volume]
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      by_cases hz : z.1 ^ 2 + z.2 ^ 2 ≤ c <;> simp [g, disk, hz]
    linarith
  have hp : Integrable ((disk c).indicator (fun _ => p)) :=
    (integrableOn_const (by rw [disk_volume]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      (disk_closed c).measurableSet
  calc
    _ = ∫ z : ℝ × ℝ, (disk c).indicator (fun _ => p) z + g z := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by simp [g, Set.indicator_apply, disk, ite_add_ite]
    _ = _ := by
      rw [integral_add hp hg, hfg, add_zero, integral_indicator (disk_closed c).measurableSet,
          setIntegral_const, Measure.real, disk_volume, ENNReal.toReal_ofReal (by positivity),
          smul_eq_mul]
      ring

private def radius (v : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.sqrt (v^2 + z.1^2 + z.2^2)

private theorem measurable_radius (v : ℝ) : Measurable (radius v) := by
  unfold radius
  fun_prop

private def radialDensity (v : ℝ) : ℝ → ℝ≥0∞ :=
  (Ici |v|).indicator (fun r => ENNReal.ofReal (2 * Real.pi * r))

private theorem measurable_density (v : ℝ) : Measurable (radialDensity v) :=
  Measurable.indicator (by fun_prop) measurableSet_Ici

private theorem density_lt_top (v r : ℝ) : radialDensity v r < ⊤ := by
  by_cases hr : |v| ≤ r <;> simp [radialDensity, hr]

/-- Distribution function of the pushforward of planar Lebesgue measure. -/
private theorem radial_dist (v t : ℝ) :
    (volume.map (radius v)) (Iic t) =
       if |v| ≤ t then ENNReal.ofReal (Real.pi * (t^2 - v^2)) else 0 := by
  rw [Measure.map_apply (measurable_radius v) measurableSet_Iic]
  by_cases ht : |v| ≤ t
  · have ht0 : 0 ≤ t := (abs_nonneg v).trans ht
    have hc : 0 ≤ t^2 - v^2 := by nlinarith [sq_abs v, abs_nonneg v]
    have he : radius v ⁻¹' Iic t = disk (t^2 - v^2) := by
      ext z
      simp only [mem_preimage, radius, mem_Iic, Real.sqrt_le_iff, ht0, true_and,
        disk, mem_setOf_eq]
      constructor <;> intro h <;> linarith
    rw [if_pos ht, he, disk_volume, max_eq_left hc]
  · have he : radius v ⁻¹' Iic t = ∅ := by
      ext z
      simp only [mem_preimage, radius, mem_Iic, notMem_empty, iff_false]
      intro h
      apply ht
      refine le_trans (Real.le_sqrt_of_sq_le ?_) h
      rw [sq_abs]
      nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    rw [if_neg ht, he, measure_empty]

private theorem density_dist (v t : ℝ) :
    (volume.withDensity (radialDensity v)) (Iic t) =
       if |v| ≤ t then ENNReal.ofReal (Real.pi * (t^2 - v^2)) else 0 := by
  rw [withDensity_apply _ measurableSet_Iic, radialDensity, lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, Ici_inter_Iic]
  by_cases ht : |v| ≤ t
  · have hcont : Continuous (fun x : ℝ => 2 * Real.pi * x) := by fun_prop
    have hnn : ∀ᵐ r : ℝ ∂volume.restrict (Icc |v| t), 0 ≤ 2 * Real.pi * r := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := |v|) (b := t))]
        with r hr
      have hr0 : 0 ≤ r := (abs_nonneg v).trans hr.1
      positivity
    rw [if_pos ht, ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc hnn,
      integral_Icc_eq_integral_Ioc, integral_const_mul, ← intervalIntegral.integral_of_le ht,
      integral_id, sq_abs]
    congr 1
    ring
  · simp [ht]

private theorem radial_map (v : ℝ) :
    volume.map (radius v) = volume.withDensity (radialDensity v) := by
  have hfinite (t : ℝ) : (volume.map (radius v)) (Iic t) ≠ ⊤ := by
    rw [radial_dist]
    split <;> simp
  have hdist (t : ℝ) : (volume.map (radius v)) (Iic t) =
      (volume.withDensity (radialDensity v)) (Iic t) := by
    rw [radial_dist, density_dist]
  apply Measure.ext_of_Ioc'
  · intro a b _
    exact (lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self)
      (lt_top_iff_ne_top.mpr (hfinite b))).ne
  · intro a b hab
    rw [← Iic_diff_Iic, measure_diff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic (hfinite a),
      measure_diff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic (by rw [← hdist]; exact hfinite a),
      hdist a, hdist b]

/-- Integrate a measurable function of the distance from a point at height v.
No integrability side hypothesis is necessary for the Bochner integral identity. -/
theorem radial (v : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z : ℝ × ℝ, f (Real.sqrt (v^2+z.1^2+z.2^2))) =
      ∫ r : ℝ, if |v| ≤ r then 2 * Real.pi * r * f r else 0 := by
  change (∫ z, f (radius v z)) = _
  rw [← integral_map (measurable_radius v).aemeasurable hf.aestronglyMeasurable,
    radial_map, integral_withDensity_eq_integral_toReal_smul (measurable_density v)
      (ae_of_all _ (density_lt_top v))]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  by_cases hr : |v| ≤ r
  · have hr0 : 0 ≤ r := (abs_nonneg v).trans hr
    simp [radialDensity, hr,
      ENNReal.toReal_ofReal (show 0 ≤ 2 * Real.pi * r by positivity)]
  · simp [radialDensity, hr]

#print axioms disk_area
#print axioms disk_affine
#print axioms radial

end Arnold1987
