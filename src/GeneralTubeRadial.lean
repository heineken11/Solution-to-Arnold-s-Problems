import GeneralTubeBase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Radial slicing in any positive even dimension. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric
open scoped ENNReal

def radialFactor (h : ℕ) : ℝ := unitBallD (h+1) * (2*((h:ℝ)+1))

lemma radialFactor_nonneg (h : ℕ) : 0 ≤ radialFactor h := by
  unfold radialFactor unitBallD
  exact mul_nonneg measureReal_nonneg (by positivity)

namespace RadialEven
variable {h : ℕ}

def rad (v : ℝ) (z : Transverse (h+1)) := Real.sqrt (v^2+‖z‖^2)

lemma measurable_rad (v : ℝ) : Measurable (rad (h:=h) v) := by unfold rad; fun_prop

def den (h : ℕ) (v : ℝ) : ℝ → ℝ≥0∞ :=
  (Ici |v|).indicator (fun r => ENNReal.ofReal (radialFactor h * r * (r^2-v^2)^h))

lemma measurable_den (v : ℝ) : Measurable (den h v) :=
  Measurable.indicator (by fun_prop) measurableSet_Ici

lemma den_lt_top (v r : ℝ) : den h v r < ⊤ := by
  by_cases hr : |v| ≤ r <;> simp [den, hr]

lemma dist_rad (v t : ℝ) :
    (volume.map (rad (h:=h) v)) (Iic t) =
       if |v| ≤ t then ENNReal.ofReal (unitBallD (h+1) * (t^2 - v^2)^(h+1)) else 0 := by
  rw [Measure.map_apply (measurable_rad v) measurableSet_Iic]
  by_cases ht : |v| ≤ t
  · have ht0 : 0 ≤ t := (abs_nonneg v).trans ht
    have hc : 0 ≤ t^2 - v^2 := by nlinarith [sq_abs v, abs_nonneg v]
    let S := closedBall (0 : Transverse (h+1)) (Real.sqrt (t^2-v^2))
    have he : rad (h:=h) v ⁻¹' Iic t = S := by
      ext z
      simp only [mem_preimage,rad,mem_Iic, Real.sqrt_le_iff,ht0,true_and,S,
        mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg z) hc]
      constructor <;> intro hx <;> linarith
    have hv : volume.real S = (t^2-v^2)^(h+1)*unitBallD (h+1) := by
      rw [Measure.addHaar_real_closedBall' volume _ (Real.sqrt_nonneg _),
        finrank_euclideanSpace_fin,pow_mul,Real.sq_sqrt hc]
      rfl
    rw [if_pos ht,he,mul_comm (unitBallD (h+1)),← hv,Measure.real,ENNReal.ofReal_toReal]
    exact (isCompact_closedBall _ _).measure_lt_top.ne
  · have he : rad (h:=h) v ⁻¹' Iic t = ∅ := by
      ext z
      simp only [mem_preimage, rad, mem_Iic, notMem_empty, iff_false]
      intro h'
      apply ht
      refine le_trans (Real.le_sqrt_of_sq_le ?_) h'
      rw [sq_abs]
      linarith [sq_nonneg ‖z‖]
    rw [if_neg ht, he, measure_empty]

lemma jac_pos {v r : ℝ} (hr : |v| ≤ r) :
    0 ≤ radialFactor h * r * (r^2-v^2)^h := by
  have hr0 := (abs_nonneg v).trans hr
  have ht : 0 ≤ r^2 - v^2 := by nlinarith [sq_abs v, abs_nonneg v]
  have hk := radialFactor_nonneg h
  positivity

lemma jac_prim (h : ℕ) (v x : ℝ) :
    HasDerivAt (fun r : ℝ => unitBallD (h+1)*(r^2-v^2)^(h+1))
      (radialFactor h * x * (x^2-v^2)^h) x := by
  have ha := ((hasDerivAt_id' x).fun_pow 2).sub_const (v^2)
  convert (ha.fun_pow (h+1)).const_mul (unitBallD (h+1)) using 1
  unfold radialFactor
  norm_num
  ring

lemma dist_den (v t : ℝ) :
    (volume.withDensity (den h v)) (Iic t) =
       if |v| ≤ t then ENNReal.ofReal (unitBallD (h+1) * (t^2 - v^2)^(h+1)) else 0 := by
  rw [withDensity_apply _ measurableSet_Iic, den, lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, Ici_inter_Iic]
  by_cases ht : |v| ≤ t
  · have hcont : Continuous (fun r : ℝ => radialFactor h * r * (r^2-v^2)^h) := by fun_prop
    have hnn : ∀ᵐ r : ℝ ∂volume.restrict (Icc |v| t), 0 ≤ radialFactor h * r * (r^2-v^2)^h := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := |v|) (b := t))]
        with r hr
      exact jac_pos hr.1
    rw [if_pos ht, ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc hnn,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => jac_prim h v x) (hcont.intervalIntegrable _ _), sq_abs]
    simp
  · simp [ht]

lemma radial_map (v : ℝ) :
    volume.map (rad (h:=h) v) = volume.withDensity (den h v) := by
  have hfinite (t : ℝ) : (volume.map (rad (h:=h) v)) (Iic t) ≠ ⊤ := by
    rw [dist_rad]
    split <;> simp
  have hdist (t : ℝ) : (volume.map (rad (h:=h) v)) (Iic t) =
      (volume.withDensity (den h v)) (Iic t) := by
    rw [dist_rad, dist_den]
  apply Measure.ext_of_Ioc'
  · intro a b _
    exact (lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self)
      (lt_top_iff_ne_top.mpr (hfinite b))).ne
  · intro a b hab
    rw [← Iic_diff_Iic, measure_diff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic (hfinite a),
      measure_diff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic (by rw [← hdist]; exact hfinite a),
      hdist a, hdist b]
end RadialEven

open RadialEven in
theorem radialAll (h : ℕ) (v : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z : Transverse (h+1), f (Real.sqrt (v^2+‖z‖^2))) =
    ∫ r : ℝ, if |v| ≤ r then radialFactor h * r * (r^2-v^2)^h * f r else 0 := by
  change (∫ z : Transverse (h+1), f (rad v z)) = _
  rw [← integral_map (measurable_rad v).aemeasurable hf.aestronglyMeasurable,
    radial_map, integral_withDensity_eq_integral_toReal_smul (measurable_den v)
      (ae_of_all _ (den_lt_top v))]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  by_cases hr : |v| ≤ r
  · simp [den, hr, ENNReal.toReal_ofReal (jac_pos (h:=h) hr)]
  · simp [den, hr]

#print axioms radialAll
end Arnold1987
