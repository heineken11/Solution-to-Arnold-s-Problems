import DiskDifference
import DiskV

/-! Composition and pairwise agreement of Taylor coefficients. -/
noncomputable section
namespace ArnoldGerms.Disk
open Filter Topology Asymptotics Metric
variable {F G : D} {r : ℕ}

theorem V_at_zero (h : G-Z ∈ V r) : G.coe 0 = 0 := by
  have hh := norm_eval_le h (z:=0) (mem_closedBall_self one_pos.le)
  simpa [coe_Z] using hh

theorem V_sub_iff : G-F ∈ V r ↔
    (fun z => G.coe z - F.coe z) =O[𝓝 (0:ℂ)] (fun z => z^(r+1)) := by
  rw [mem_V_iff]
  exact Iff.of_eq (by rw [show (G-F).coe = fun z => G.coe z - F.coe z from funext (coe_sub _ _)])

theorem V_iterate (I : ℕ → D → D) (h0 : ∀ G, I 0 G = G)
    (hi : ∀ n G, ‖I n G‖ < 2 → ∀ z ∈ closedBall (0:ℂ) 1,
      (I (n+1) G).coe z = -2 * G.coe (-(I n G).coe z/2))
    {n : ℕ} (hG : ∀ i < n, ‖I i G‖ < 2) (hF : ∀ i < n, ‖I i F‖ < 2)
    (hg : G-Z ∈ V 1) (hf : F-Z ∈ V 1) (hd : G-F ∈ V r) :
    (I n G).coe 0 = 0 ∧ (I n F).coe 0 = 0 ∧ I n G - I n F ∈ V r := by
  have hg' := V_at_zero hg
  have hf' := V_at_zero hf
  induction n with
  | zero =>
    rw [h0,h0]
    exact ⟨hg',hf',hd⟩
  | succ n ih =>
    obtain ⟨hu,hv,hh⟩ := ih (fun i h => hG i (Nat.lt_succ_of_lt h))
      (fun i h => hF i (Nat.lt_succ_of_lt h))
    have hg₁ := hi n G (hG n (Nat.lt_succ_self _))
    have hf₁ := hi n F (hF n (Nat.lt_succ_self _))
    have hz : (0:ℂ) ∈ closedBall (0:ℂ) 1 := mem_closedBall_self one_pos.le
    refine ⟨by simp [hg₁ 0 hz,hu,hg'], by simp [hf₁ 0 hz,hv,hf'], V_sub_iff.mpr ?_⟩
    have hu' := conjugate_difference (analytic F (by simp : ‖(0:ℂ)‖ < 1))
      (analytic (I n G) (by simp)) (analytic (I n F) (by simp))
      hu hv (V_sub_iff.mp hd) (V_sub_iff.mp hh)
    refine hu'.congr' ?_ EventuallyEq.rfl
    filter_upwards [closedBall_mem_nhds (0:ℂ) zero_lt_one] with z hz'
    rw [hg₁ z hz',hf₁ z hz']




theorem V_iteration_small (I : ℕ → D → D) (h0 : ∀ G, I 0 G = G)
    (hi : ∀ n G, ‖I n G‖ < 2 → ∀ z ∈ closedBall (0:ℂ) 1,
      (I (n+1) G).coe z = -2 * G.coe (-(I n G).coe z/2))
    (hs : ∀ n, ∀ᶠ G in 𝓝 Z, ∀ i ≤ n, ‖I i G‖ < 3/2) (n : ℕ) :
    ∀ᶠ p : D × D in 𝓝 (Z,Z), p.1-Z ∈ V 1 → p.2-Z ∈ V 1 →
      ∀ r : ℕ, p.1-p.2 ∈ V r → I n p.1 - I n p.2 ∈ V r := by
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually (hs n),tendsto_snd.eventually (hs n)]
    with p hg hf hg' hf' r hd
  exact (V_iterate I h0 hi
    (n:=n) (fun i h => (hg i h.le).trans (by norm_num))
      (fun i h => (hf i h.le).trans (by norm_num)) hg' hf' hd).2.2

#print axioms V_iteration_small
end ArnoldGerms.Disk
