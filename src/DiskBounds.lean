import DiskIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Contraction bounds for the dilated composition at the identity -/
noncomputable section
namespace ArnoldGerms.Disk

theorem pointwise_shrink (r : ℕ) {v : ℂ → ℂ} {M : ℝ} (hm : 0 ≤ M)
    (hv : ∀ z ∈ Metric.closedBall (0:ℂ) 1, ‖v z‖ ≤ M * ‖z‖^(r+1))
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖-2 * v (-z/2)‖ ≤ (2:ℝ)⁻¹ ^ r * M := by
  have ha : ‖-z / 2‖ ≤ (2:ℝ)⁻¹ := by
    rw [norm_div, norm_neg, Complex.norm_ofNat, ← one_div]
    exact div_le_div_of_nonneg_right hz (by norm_num)
  have hk : -z/2 ∈ Metric.closedBall (0:ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ha.trans (by norm_num)
  rw [norm_mul, norm_neg, Complex.norm_ofNat]
  calc
    _ ≤ 2 * (M * ‖-z / 2‖^(r+1)) := mul_le_mul_of_nonneg_left (hv _ hk) (by norm_num)
    _ ≤ 2 * (M * (2⁻¹:ℝ)^(r+1)) := by gcongr
    _ = _ := by rw [pow_succ]; ring

theorem scale_half {d r : ℕ} (hr : d < r) :
    (((2:ℕ)^d : ℕ) : ℝ) * (2:ℝ)⁻¹ ^ r ≤ 1/2 := by
  push_cast
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num), one_mul,
    ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) hr

theorem iteration_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × E → E} {a : E} (h : F (a,a) = a) (hf : AnalyticAt ℂ F (a,a))
    (hd : ∀ p : E × E, fderiv ℂ F (a,a) p = p.2 + F (p.1,a)) (n r : ℕ) (v : E)
    (hc : ‖F (v,a)‖ ≤ (2:ℝ)⁻¹ ^ r * ‖v‖) :
    ‖fderiv ℂ (iteration F n) a v - v‖ ≤ n * (2:ℝ)⁻¹ ^ r * ‖v‖ := by
  rw [iteration_deriv h hf hd, add_sub_cancel_left, mul_assoc]
  exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left hc (by positivity))

#print axioms iteration_estimate
end ArnoldGerms.Disk
