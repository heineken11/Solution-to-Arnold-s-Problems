import DiskBase
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Cauchy coefficient functionals on the disk algebra. -/
noncomputable section
namespace ArnoldGerms.Disk
open Metric Filter Topology
open scoped NNReal ENNReal

theorem hasSeries (F : D) :
    HasFPowerSeriesOnBall F.coe (cauchyPowerSeries F.coe 0 1) 0 1 := by
  have hd : DiffContOnCl ℂ F.coe (ball 0 1) := by
    refine ⟨diff F,?_⟩
    rw [closure_ball _ one_ne_zero]
    exact continuousOn_coe F
  simpa only [NNReal.coe_one, ENNReal.coe_one] using
    (hd.hasFPowerSeriesOnBall (R:=1) one_pos)

private def coefLinear (n : ℕ) : D →ₗ[ℂ] ℂ where
  toFun F := (cauchyPowerSeries F.coe 0 1).coeff n
  map_add' F G := by
    have h := (hasSeries (F+G)).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      ((hasSeries F).hasFPowerSeriesAt.add (hasSeries G).hasFPowerSeriesAt)
      (Eventually.of_forall (coe_add F G))
    rw [h]
    rfl
  map_smul' c F := by
    have h := (hasSeries (c • F)).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      ((hasSeries F).hasFPowerSeriesAt.const_smul (c := c))
      (Eventually.of_forall (coe_smul c F))
    rw [h]
    rfl

private lemma coef_bound (n : ℕ) (F : D) : ‖coefLinear n F‖ ≤ 1 * ‖F‖ := by
  change ‖cauchyPowerSeries F.coe 0 1 n (fun _ => 1)‖ ≤ _
  rw [cauchyPowerSeries_apply]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const zero_le_one
  intro z hz
  have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  simpa only [norm_smul, norm_pow, norm_div, norm_inv, norm_one, sub_zero, hz', div_one,
      one_pow,inv_one,one_mul] using norm_coe_le F z

def coeff (n : ℕ) : D →L[ℂ] ℂ := (coefLinear n).mkContinuous 1 (coef_bound n)

theorem coeff_norm (n : ℕ) : ‖coeff n‖ ≤ 1 :=
  (coefLinear n).mkContinuous_norm_le zero_le_one (coef_bound n)

theorem coeff_apply (n : ℕ) (F : D) : coeff n F = (cauchyPowerSeries F.coe 0 1).coeff n := rfl

theorem coeff_hasSum (F : D) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => coeff n F * z^n) (F.coe z) := by
  have hz' : z ∈ EMetric.ball (0:ℂ) 1 := by
    rw [← ENNReal.coe_one, Metric.emetric_ball_nnreal]
    simpa [Metric.mem_ball] using hz
  have h := (hasSeries F).hasSum hz'
  simpa only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,
    coeff_apply, mul_comm] using h

#print axioms coeff_norm
#print axioms coeff_hasSum
end ArnoldGerms.Disk
