import DiskTaylor
import DiskPsi

/-! Every sufficiently small pair of arguments preserves its order of
agreement at zero through the conjugated compositions. -/
noncomputable section
namespace ArnoldGerms.Disk
open Filter Topology

theorem psi_preserve (n : ℕ) :
    ∀ᶠ p : D × D in 𝓝 (Z,Z), p.1-Z ∈ V 1 → p.2-Z ∈ V 1 →
      ∀ r : ℕ, p.1-p.2 ∈ V r → psi n p.1 - psi n p.2 ∈ V r := by
  refine V_iteration_small psi psi_zero ?_ psi_uniform n
  intro i G hi z hz
  rw [psi_succ]
  exact comp_apply (G,psi i G) hi z hz

#print axioms psi_preserve
end ArnoldGerms.Disk


