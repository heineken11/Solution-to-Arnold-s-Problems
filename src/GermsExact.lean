import GermsOrdinary

/-!
# Exact holomorphic approximants in the inductive construction
Although only finite jets were needed for the unbounded growth proof, each
stage can also be chosen with its distinguished word exactly the identity.
The preceding word is the monomial flow, by uniqueness on its jet fiber.
-/
noncomputable section
namespace ArnoldGerms
open PowerSeries Filter Topology
set_option maxHeartbeats 850000

theorem resonant_odd {h : S} {d : ℕ} (hh : Fix h) (t : Word) (hd : 0 < d)
    (hs : Same (d+1) (run h (word t)) X) (hn : coeff (d+1) (run h (word t)) ≠ 0)
    (he : run h (word (next t d)) = X) : Odd d := by
  rcases Nat.even_or_odd d with hv|ho
  · have hk : 1 < d+1 := by omega
    have hcs := copies_same hh _ hk (rotate_same hh t hs) (2^d)
    have hc := (same_comp hk hcs.1 hs).2
    rw [← run_append hh,← next_word,he,coeff_X,if_neg (ne_of_gt hk),hcs.2,run_word hh,
      run_L hh,coeff_smul,smul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,b,hv.neg_pow] at hc
    rw [run_word hh,pow_succ,b,hv.neg_pow] at hn
    apply False.elim
    apply hn
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    rw [mul_zero]
    exact (by ring : _ = (2:ℂ)^d*(-2 * coeff (d+1) (run h t)) +
        coeff (d+1) (run h t)*(2^d * -2)).trans hc.symm
  · exact ho

namespace Ordinary
lemma identify_flow {f : Fn} (hf : Anal f) (hz : f 0 = 0) {d : ℕ} (hd : Odd d)
    (hs : Same (d+1) (tay f) X) (hi : ∀ᶠ z in 𝓝 0, Flow.psi d f z = z) :
    ∀ᶠ z in 𝓝 0, f z = Flow.P d (coeff (d+1) (tay f)) z := by
  let t := coeff (d+1) (tay f)
  have he := Flow.analytic hd.pos.ne' t
  have hp := flow_jet hd.pos.ne' t
  have hψ := psi_taylor hf hz d
  have hπ := psi_taylor he (by simp [Flow.P]) d
  have h1 := (germ_eq hψ.1 analyticAt_id).mp hi
  have h2 := (germ_eq hπ.1 analyticAt_id).mp (Flow.cancellation hd t)
  rw [hψ.2] at h1
  rw [hπ.2] at h2
  apply (germ_eq hf he).mpr
  apply formal_unique (hp.1.tang (by have := hd.pos; omega)) (hs.tang (by have := hd.pos; omega))
    (grow_live first_live hd.pos) _ (h1.trans h2.symm)
  exact same_succ_iff.mpr ⟨hs.chain hp.1.flip,hp.2.symm⟩
end Ordinary

namespace Controlled
open Ordinary
variable (A : ℕ → ℝ)

def H (j : ℕ) : Fn := (series (exactSeries A j)).sum

lemma H_spec (j : ℕ) : Anal (H A j) ∧ H A j 0 = 0 ∧ tay (H A j) = exactSeries A j := by
  let p := series (exactSeries A j)
  have he : (1:ENNReal) ≤ p.radius := by
    have hc (n : ℕ) : ‖coeff n (exactSeries A j)‖ ≤ 2 :=
      (Finset.single_le_sum (f := fun i => ‖coeff i (exactSeries A j)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
        (exact_bound A j _)
    have hr := p.le_radius_of_bound 2 (r := 1) (fun n => by
      simpa only [p,series,FormalMultilinearSeries.ofScalars_norm,NNReal.coe_one,one_pow,mul_one]
        using hc n)
    rwa [ENNReal.coe_one] at hr
  have hp : HasFPowerSeriesAt (H A j) (series (exactSeries A j)) 0 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos he)).hasFPowerSeriesAt
  have ht := tay_of_series hp
  refine ⟨hp.analyticAt, ?_,ht⟩
  rw [← tay_zero (H A j),ht]
  exact (exact_spec A j).1.1

theorem exact_identity (j : ℕ) :
    ∀ᶠ z in 𝓝 0, W (H A j) (seq A j).t z = z := by
  obtain ⟨ha,hz,ht⟩ := H_spec A j
  obtain ⟨hf,_,he⟩ := holomorphic ha hz (seq A j).t
  apply (germ_eq hf analyticAt_id).mpr
  rw [he,ht,(exact_spec A j).2.2,tay_id]

def time (j : ℕ) := coeff ((seq A (j+1)).d+1) (base (exactSeries A (j+1)) (seq A j).t)

theorem exact_time (j : ℕ) :
    Odd (seq A (j+1)).d ∧ time A j ≠ 0 ∧
    ‖time A j‖ ≤ 8*(node A (j+1)).p/16 ∧
    (∀ᶠ z in 𝓝 0, W (H A (j+1)) (seq A j).t z = Flow.P (seq A (j+1)).d (time A j) z) := by
  let s := seq A j
  let r := seq A (j+1)
  have h := step A j
  have hd : 0 < r.d := lt_of_le_of_lt (Nat.zero_le _) h.degree
  have hk : r.d+1 ≠ 1 := by omega
  have ht := exact_spec A (j+1)
  have hc : Same (r.d+2) (base (exactSeries A (j+1)) s.t) (base r.h s.t) :=
    run_same ht.1.1 r.tg.1 ht.2.1 _
  have hs : Same (r.d+1) (base (exactSeries A (j+1)) s.t) X :=
    (hc.weaken (Nat.le_succ _)).chain h.high
  have hn : time A j ≠ 0 := by
    obtain ⟨i,hi,he⟩ := h.locks (word s.t) (List.length_pos_iff.mp s.positive) le_rfl
    change i < r.d+2 at hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl'|hi'
    · subst i
      show coeff (r.d+1) (base (exactSeries A (j+1)) s.t) ≠ 0
      rw [hc _ hi]
      change coeff (r.d+1) (base r.h s.t) ≠ coeff (r.d+1) (X:S) at he
      rwa [coeff_X,if_neg hk] at he
    · exact (he (h.high _ hi')).elim
  have he : base (exactSeries A (j+1)) (next s.t r.d) = X := by
    have sh : r.t = next s.t r.d := h.shape
    rw [← sh]
    exact ht.2.2
  have ho : Odd r.d := resonant_odd ht.1.1 s.t hd hs hn he
  refine ⟨ho,hn,?_,?_⟩
  · have hu : ‖coeff (r.d+1) (base r.h s.t-X)‖ ≤ 8*(node A (j+1)).p/16 := h.leading
    rw [map_sub,coeff_X,if_neg hk,sub_zero] at hu
    exact (congrArg norm (hc (r.d+1) (Nat.lt_succ_self _))).le.trans hu
  · obtain ⟨ha,hz,hu⟩ := H_spec A (j+1)
    obtain ⟨hf,hf0,hw⟩ := holomorphic ha hz s.t
    rw [hu] at hw
    have hh := exact_identity A (j+1)
    change ∀ᶠ z in 𝓝 0, W (H A (j+1)) r.t z = z at hh
    rw [show r.t = next s.t r.d from h.shape,next_psi] at hh
    have hg := identify_flow hf hf0 ho (by rw [hw]; exact hs) hh
    rw [hw] at hg
    exact hg

#print axioms exact_identity
#print axioms exact_time
end Controlled
end ArnoldGerms
