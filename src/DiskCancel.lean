import DiskPerturb
import DiskPsi

/-! Exact cancellation of the lifted perturbation on the entire closed disk. -/
noncomputable section
namespace ArnoldGerms.Disk
open Filter Topology Metric
variable {r n : ℕ} {t z : ℂ}

theorem eq_of_germ {F G : D} (h : F.coe =ᶠ[𝓝 0] G.coe) : F = G := by
  have hh (A : D) : AnalyticOnNhd ℂ A.coe (ball 0 1) :=
    (diff A).analyticOnNhd isOpen_ball
  have he := (hh F).eqOn_of_preconnected_of_eventuallyEq (hh G)
    (convex_ball (0:ℂ) 1).isPreconnected (mem_ball_self one_pos) h
  have he' := he.of_subset_closure (continuousOn_coe F) (continuousOn_coe G)
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
  exact ext fun z hz => he' (by simpa [mem_closedBall] using hz)

private theorem psi_flow (ht : ‖(r:ℂ)*t‖ < 1)
    (h : ∀ i < n, ‖psi i (perturbation r t)‖ < 2) (hz : ‖z‖ ≤ 1) :
    (psi n (perturbation r t)).coe z =
      (Flow.conjugate (Flow.P r t))^[n] (Flow.P r t z) := by
  induction n with
  | zero => exact perturbation_apply ht hz
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self _)
    have hh : ‖-(psi n (perturbation r t)).coe z / 2‖ ≤ 1 := by
      rw [norm_div,norm_neg,show ‖(2:ℂ)‖ = 2 by norm_num]
      linarith [norm_coe_le (psi n (perturbation r t)) z]
    rw [psi_succ,comp_apply (perturbation r t,psi n (perturbation r t)) hn z
      (by simpa [mem_closedBall] using hz),Function.iterate_succ_apply']
    change -2 * (perturbation r t).coe (-(psi n (perturbation r t)).coe z / 2) = _
    rw [perturbation_apply ht hh, ih (fun i hi => h i (by omega)), Flow.conjugate,b]
    congr 2
    ring

theorem perturbation_cancels (hr : Odd r) :
    ∀ᶠ t : ℂ in 𝓝 0, psi (2^r) (perturbation r t) = Z := by
  have hc : ContinuousAt (fun u : ℂ => ‖(r:ℂ)*u‖) 0 := by fun_prop
  have hh : ∀ᶠ u : ℂ in 𝓝 0, ‖(r:ℂ)*u‖ < 1 :=
    hc.eventually_lt continuousAt_const (by simp)
  filter_upwards [hh,(perturbation_tendsto r).eventually (psi_uniform (2^r))] with u hu h
  apply eq_of_germ
  filter_upwards [Flow.cancellation hr u, closedBall_mem_nhds (0:ℂ) one_pos] with z hz hz'
  have hn : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz'
  have hp (i : ℕ) (hi : i < 2^r) : ‖psi i (perturbation r u)‖ < 2 :=
    (h i hi.le).trans (by norm_num)
  rw [coe_Z hn, psi_flow hu hp hn]
  exact hz

theorem solve_cancelled {F : D → D} {x : D} (hr : Odd r)
    (hx : F x = Z) (hi : SliceInverse F x (V r)) :
    ∃ G : ℂ → D, Tendsto G (𝓝 0) (𝓝 x) ∧ (∀ t, G t - x ∈ V r) ∧
      ∀ᶠ t : ℂ in 𝓝 0, F (G t) = perturbation r t ∧
        psi (2^r) (F (G t)) = Z ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → (F (G t)).coe z = Flow.P r t z) := by
  obtain ⟨G,hG,hv,he⟩ := solve_perturbation (show r ≠ 0 by obtain ⟨k,hk⟩ := hr; omega) hx hi
  refine ⟨G,hG,hv,?_⟩
  have hc : ContinuousAt (fun u : ℂ => ‖(r:ℂ)*u‖) 0 := by fun_prop
  have hh : ∀ᶠ u : ℂ in 𝓝 0, ‖(r:ℂ)*u‖ < 1 :=
    hc.eventually_lt continuousAt_const (by simp)
  filter_upwards [he,perturbation_cancels hr,hh] with t ht ht' ht''
  rw [ht]
  exact ⟨rfl,ht',fun z hz => perturbation_apply ht'' hz⟩

#print axioms perturbation_cancels
#print axioms solve_cancelled
end ArnoldGerms.Disk
