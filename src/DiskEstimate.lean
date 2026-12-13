import DiskPsi
import DiskV
import DiskBounds

/-! # The derivative and its bound on each closed Taylor subspace -/
noncomputable section
namespace ArnoldGerms.Disk

theorem psi_deriv (n : ℕ) (v : D) :
    fderiv ℂ (psi n) Z v = v + n • comp (v,Z) :=
  iteration_deriv comp_Z (comp_analytic (Z,Z)
    (by change ‖Z‖ < 2; rw [norm_Z]; norm_num)) comp_deriv n v

theorem comp_shrink (r : ℕ) (v : D) (hv : v ∈ V r) :
    ‖comp (v,Z)‖ ≤ (2:ℝ)⁻¹ ^ r * ‖v‖ := by
  apply (norm_le_iff _ (by positivity)).mpr
  intro z hz
  have hz' : z ∈ Metric.closedBall (0:ℂ) 1 := by simpa using hz
  rw [comp_apply (v,Z) (by change ‖Z‖ < 2; rw [norm_Z]; norm_num) _ hz', coe_Z hz]
  exact pointwise_shrink r (v:=v.coe) (norm_nonneg v)
    (fun _ hu => norm_eval_le hv hu) z hz

theorem psi_estimate (n r : ℕ) (v : D) (hv : v ∈ V r) :
    ‖(fderiv ℂ (psi n) Z) v - v‖ ≤ n * (2:ℝ)⁻¹ ^ r * ‖v‖ :=
  iteration_estimate comp_Z (comp_analytic (Z,Z)
    (by change ‖Z‖ < 2; rw [norm_Z]; norm_num)) comp_deriv n r v (comp_shrink r v hv)

theorem psi_half {d r : ℕ} (hr : d < r) (v : D) (hv : v ∈ V r) :
    ‖(fderiv ℂ (psi (2^d)) Z) v - v‖ ≤ (1/2:ℝ) * ‖v‖ :=
  (psi_estimate _ r v hv).trans (mul_le_mul_of_nonneg_right (scale_half hr) (norm_nonneg _))

#print axioms psi_deriv
#print axioms psi_half
end ArnoldGerms.Disk
