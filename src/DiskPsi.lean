import DiskIteration
import DiskComp

/-! # The disk-algebra iterates and their analytic dependence -/
noncomputable section
namespace ArnoldGerms.Disk
open Filter Topology

/-- Starting with G, apply its conjugate by z ↦ -2z successively n times.
The map in equation (3) is psi (2^d). -/
def psi : ℕ → D → D := iteration comp

@[simp] theorem psi_zero (G : D) : psi 0 G = G := rfl
theorem psi_succ (n : ℕ) (G : D) : psi (n+1) G = comp (G,psi n G) := rfl

theorem psi_Z (n : ℕ) : psi n Z = Z :=
  iteration_fixed comp_Z n

theorem psi_analytic (n : ℕ) : AnalyticAt ℂ (psi n) Z :=
  iteration_analytic comp_Z (comp_analytic (Z,Z) (by change ‖Z‖ < 2; rw [norm_Z]; norm_num)) n

theorem psi_small (n : ℕ) : ∀ᶠ G in 𝓝 Z, ‖psi n G‖ < 2 :=
  (psi_analytic n).continuousAt.norm.eventually_lt continuousAt_const
    (by rw [psi_Z,norm_Z]; norm_num)

theorem psi_uniform (n : ℕ) : ∀ᶠ G in 𝓝 Z, ∀ i ≤ n, ‖psi i G‖ < 3/2 := by
  have hh (i : ℕ) : ∀ᶠ G in 𝓝 Z, ‖psi i G‖ < 3/2 :=
    (psi_analytic i).continuousAt.norm.eventually_lt continuousAt_const
      (by rw [psi_Z,norm_Z]; norm_num)
  induction n with
  | zero => simpa using hh 0
  | succ n ih =>
    filter_upwards [ih,hh (n+1)] with G h k
    intro i hi
    rcases hi.eq_or_lt with rfl|hs
    · exact k
    · exact h i (by omega)

theorem psi_eval {G : D} {n : ℕ} (h : ∀ i < n, ‖psi i G‖ < 2)
    (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) 1) :
    (psi n G).coe z = (fun w : ℂ => -2 * G.coe (-w/2))^[n] (G.coe z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [psi_succ,comp_apply (G,psi n G) (h _ (Nat.lt_succ_self _)) z hz, Function.iterate_succ_apply']
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

#print axioms psi_analytic
#print axioms psi_eval
end ArnoldGerms.Disk
