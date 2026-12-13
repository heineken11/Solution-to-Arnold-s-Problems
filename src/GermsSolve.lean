import GermsControl

/-!
# Exact formal inversion on a prescribed jet

Above the final resonant degree the coefficient of each new unknown is
nonzero. A target with the same initial jet therefore has a unique formal
preimage with the prescribed initial jet.
-/
noncomputable section
namespace ArnoldGerms
open PowerSeries Filter Topology
set_option maxHeartbeats 650000

variable {h g f : S} {k d : ℕ} {t : Word}

lemma Same.flip (hs : Same k h g) : Same k g h := fun i hi => (hs i hi).symm

theorem formal_injective (hh : Tang h) (hg : Tang g) (hl : Live t d)
    (hs : Same (d+2) g h) (he : Same k (base g t) (base h t)) :
    Same k g h := by
  induction k with
  | zero => exact hs.weaken (Nat.zero_le _)
  | succ k ih =>
    by_cases hk : k+1 ≤ d+2
    · exact hs.weaken hk
    have hu := ih (he.weaken (Nat.le_succ k))
    rw [same_succ_iff]
    refine ⟨hu,?_⟩
    cases k with
    | zero => omega
    | succ k =>
      have hm := run_change hg hh hu (word t)
      have hr : coeff (k+1) (run g (word t)) = coeff (k+1) (run h (word t)) := he _ (by omega)
      rw [hr,sub_self] at hm
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        ((mul_eq_zero.mp hm.symm).resolve_right (hl.2 _ (by omega)))).resolve_right
          (zpow_ne_zero _ b0))

theorem formal_unique (hh : Tang h) (hg : Tang g) (hl : Live t d)
    (hs : Same (d+2) g h) (he : base g t = base h t) : g = h := by
  ext i
  exact formal_injective hh hg hl hs (k := i+1) (by rw [he]; exact same_refl _ _) i
    (Nat.lt_succ_self _)

theorem fill_target (hh : Tang h) (hl : Live t d)
    (hs : Same (d+2) (base h t) f) (n : ℕ) :
    ∃ g : S, Tang g ∧ Same (d+2) g h ∧ Same n (base g t) f := by
  induction n with
  | zero => exact ⟨h,hh,same_refl _ _,hs.weaken (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases hn : n+1 ≤ d+2
    · exact ⟨h,hh,same_refl _ _,hs.weaken hn⟩
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨g,hg,hgh,hw⟩ := ih
      let w := word t
      let c := (coeff (n+1) f - coeff (n+1) (run g w)) / factor w n
      have hf : factor w n ≠ 0 := mul_ne_zero (zpow_ne_zero _ b0) (hl.2 _ (by omega))
      have hgs := bump_same g n c
      have ht := hgs.keep hg (by omega)
      refine ⟨bump g n c, ht, (hgs.weaken (by omega)).chain hgh, ?_⟩
      rw [same_succ_iff]
      refine ⟨(run_same ht.1 hg.1 hgs _).chain hw, ?_⟩
      rw [base,bump_change hg (by omega)]
      unfold c
      rw [div_mul_cancel₀ _ hf]
      ring

theorem formal_preimage (hh : Tang h) (hl : Live t d) (hs : Same (d+2) (base h t) f) :
    ∃ g : S, Tang g ∧ Same (d+2) g h ∧ base g t = f := by
  choose v hv sv av using fill_target hh hl hs
  let g : S := mk fun i => coeff i (v (i+1))
  have hs' : Same (d+2) g h := by
    intro i hi
    rw [show coeff i g = _ from coeff_mk _ _]
    exact sv _ _ hi
  have ht := hs'.keep hh (by omega)
  refine ⟨g,ht,hs',?_⟩
  ext i
  have hgi : Same (i+1) g (v (i+1)) := by
    intro k hk
    rw [show coeff k g = _ from coeff_mk _ _]
    exact formal_injective (hv _) (hv _) hl ((sv _).chain (sv _).flip)
      ((av (k+1)).chain ((av (i+1)).weaken (by omega)).flip) k (Nat.lt_succ_self _)
  exact (run_same ht.1 (hv _).1 hgi (word t) i (Nat.lt_succ_self _)).trans
    (av (i+1) i (Nat.lt_succ_self _))

namespace Controlled
variable (A : ℕ → ℝ)

def exactSeries (j : ℕ) : S :=
  (formal_preimage (seq A j).tg (seq A j).live (f := X) (seq A j).zeroJet).choose

theorem exact_spec (j : ℕ) : Tang (exactSeries A j) ∧
    Same ((seq A j).d + 2) (exactSeries A j) (seq A j).h ∧
      base (exactSeries A j) (seq A j).t = X :=
  (formal_preimage (seq A j).tg (seq A j).live (f := X) (seq A j).zeroJet).choose_spec

theorem exact_agree (j : ℕ) :
    Same ((seq A j).d + 2) (exactSeries A j) (limit A) :=
  (exact_spec A j).2.1.chain (stable A j).flip

theorem exact_earlier {j k : ℕ} (hj : j ≤ k) :
    Same ((seq A j).d + 2) (exactSeries A k) (seq A j).h :=
  ((exact_spec A k).2.1.weaken
    (Nat.add_le_add_right ((increase_d A).monotone hj) 2)).chain (same_later A hj)

theorem exact_budget (k n : ℕ) {j : ℕ} (hj : j ≤ k) :
    J (base (exactSeries A k) (seq A j).t-X) n ≤ (node A j).p := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [(exact_spec A k).2.2,sub_self]
    simpa [J] using (node A k).pos.le
  | of_succ j hj ih =>
    let u := node A j
    let v := node A (j+1)
    have h : Link A j u v := step A j
    have hd : 0 < v.s.d := lt_of_le_of_lt (Nat.zero_le _) h.degree
    have hf := (exact_spec A k).1.1
    have st : Same (v.s.d+2) (base (exactSeries A k) u.s.t) (base v.s.h u.s.t) :=
      run_same hf v.s.tg.1 (exact_earlier A hj) _
    have hs := (st.weaken (Nat.le_succ (v.s.d+1))).chain h.high
    have hc : ‖coeff (v.s.d+1) (base (exactSeries A k) u.s.t-X)‖ ≤ 8*v.p/16 := by
      rw [map_sub,st _ (Nat.lt_succ_self _),← map_sub]
      exact h.leading
    apply le_trans _ h.boundBudget
    apply inverse_bound hf u.s.t hd h.small hs hc
    rw [← h.shape,show 8*v.p/8 = v.p by ring]
    exact ih

theorem exact_bound (k n : ℕ) : J (exactSeries A k) n ≤ 2 := by
  have hf := (exact_spec A k).1.1
  have hh : base (exactSeries A k) (seq A 0).t = exactSeries A k := by
    change run (exactSeries A k) [false,true] = exactSeries A k
    rw [run_B hf,run_L hf,run_nil,inv_smul_smul₀ b0,comp_X_right]
  have h := exact_budget A k n (Nat.zero_le _)
  rw [hh] at h
  have h' : J (exactSeries A k-X) n ≤ 1 := h
  have h2 := J_add (exactSeries A k-X) X n
  rw [sub_add_cancel] at h2
  linarith [J_X n]

#print axioms formal_unique
#print axioms formal_preimage
#print axioms exact_bound
end Controlled
end ArnoldGerms
