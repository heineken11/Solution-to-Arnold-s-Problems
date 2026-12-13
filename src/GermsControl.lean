import GermsInverse
/-! Take the free coefficient near the root for the selected word, avoiding
all forbidden values. The budgets shrink along the chain of stages. -/
set_option maxHeartbeats 850000
noncomputable section
namespace ArnoldGerms.Controlled
open PowerSeries Filter Topology

variable {h g : S} {k d r : ℕ}

theorem lock_small (hh : Tang h) (w₀ : Word) (hl : events w₀ ≠ [])
    (hd : w₀.length < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℂ, ‖coeff (d+1) (run (bump h d c) w₀-X)‖ < ε ∧
      ∀ w : Word, w ≠ [] → w.length ≤ w₀.length →
      Locked (d+2) (run (bump h d c) w) := by
  let root : Word → ℂ := fun w =>
    (coeff (d+1) (X : S) - coeff (d+1) (run h w)) / factor w d
  let f (z : ℂ) := coeff (d+1) (run h w₀) + z * factor w₀ d - coeff (d+1) (X : S)
  have he : f (root w₀) = 0 := by
    have hne : factor w₀ d ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ b0) (weight_ne _ _ hl (hd.trans Nat.lt_two_pow_self))
    unfold f root
    rw [div_mul_cancel₀ _ hne]
    ring
  have hc : Continuous (fun z => ‖f z‖) := by unfold f; fun_prop
  have ht := hc.continuousAt (x := root w₀)
  have hm : {z | ‖f z‖ < ε} ∈ 𝓝 (root w₀) := ht (gt_mem_nhds (by simpa only
    [he,norm_zero] using hε : ‖f (root w₀)‖ < ε))
  obtain ⟨c,hc,hc'⟩ := (infinite_of_mem_nhds _ hm).exists_notMem_finite
    ((List.finite_length_le Bool w₀.length).image root)
  refine ⟨c, ?_, ?_⟩
  · rw [map_sub, bump_change hh (by omega)]
    exact hc
  intro w hw hlen
  by_cases h0 : events w = []
  · have hb := (bump_same h d c).keep hh (by omega)
    exact ⟨1, by omega, pure_ne hb.1 w h0 hw⟩
  have hne : factor w d ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ b0) (weight_ne _ _ h0
      ((hlen.trans_lt hd).trans Nat.lt_two_pow_self))
  refine ⟨d+1, Nat.lt_succ_self _, ?_⟩
  intro heq
  rw [bump_change hh (by omega)] at heq
  apply hc'
  refine ⟨w,hlen,?_⟩
  unfold root
  rw [div_eq_iff hne]
  exact (sub_eq_iff_eq_add'.mpr heq.symm)

structure Node where
  s : Stage
  p : ℝ
  pos : 0 < p

structure Link (A : ℕ → ℝ) (j : ℕ) (u v : Node) : Prop extends Connect A j u.s v.s where
  shape : v.s.t = next u.s.t v.s.d
  small : Small (8*v.p) v.s.d
  boundBudget : 8*v.p ≤ u.p
  leading : ‖coeff (v.s.d+1) (base v.s.h u.s.t-X)‖ ≤ 8*v.p/16

theorem advance (A : ℕ → ℝ) (j : ℕ) (u : Node) : ∃ v, Link A j u v := by
  let s := u.s
  obtain ⟨N,hN⟩ := exists_nat_gt (((j:ℝ)+1) * (1 + A s.len))
  let r := 2 * (s.d + s.len + N) + 1
  have hodd : Odd r := ⟨_,rfl⟩
  have hrd : s.d < r := by unfold r; omega
  have hrm : s.len < r := by unfold r; omega
  have hrN : N < r := by unfold r; omega
  obtain ⟨g,hg,hgh,hw⟩ := fill s.tg s.live s.zeroJet hrd
  obtain ⟨p,hp,hpu,hsm⟩ := small_exists r u.pos
  have hv : events (word s.t) ≠ [] := by
    intro he
    have hw' := s.live.2 r hrd
    simp [weight,he] at hw'
  obtain ⟨c,hb,hc⟩ := lock_small hg (word s.t) hv hrm (by positivity : 0 < p/16)
  have hs := bump_same g r c
  have ht := hs.keep hg (by omega)
  have he := (run_same ht.1 hg.1 hs _).chain hw
  let v : Stage := ⟨bump g r c, next s.t r, r, ht, grow_live s.live hrd, kill ht.1 s.t hodd he⟩
  have hcon : Connect A j s v := ⟨hrd, grow_longer s.t r, hN.trans (Nat.cast_lt.mpr hrN),
    (hs.weaken (by omega)).chain hgh, he, hc⟩
  have h8 : 8*(p/8) = p := by ring
  refine ⟨⟨v,p/8,by positivity⟩, hcon, rfl, ?_, ?_, ?_⟩
  · change Small (8*(p/8)) r
    rw [h8]
    exact hsm
  · change 8*(p/8) ≤ u.p
    exact h8.le.trans hpu.le
  · change ‖coeff (r+1) (run (bump g r c) (word s.t) - X)‖ ≤ 8*(p/8)/16
    rw [h8]
    exact hb.le

def node (A : ℕ → ℝ) : ℕ → Node :=
  Nat.rec ⟨start,1,one_pos⟩ (fun j u => (advance A j u).choose)

def seq (A : ℕ → ℝ) (j : ℕ) := (node A j).s

theorem step (A : ℕ → ℝ) (j : ℕ) : Link A j (node A j) (node A (j+1)) :=
  (advance A j (node A j)).choose_spec

theorem increase_d (A : ℕ → ℝ) : StrictMono (fun j => (seq A j).d) :=
  strictMono_nat_of_lt_succ fun j => (step A j).degree

theorem increase_len (A : ℕ → ℝ) : StrictMono (fun j => (seq A j).len) :=
  strictMono_nat_of_lt_succ fun j => (step A j).length

theorem same_later (A : ℕ → ℝ) {j n : ℕ} (hj : j ≤ n) :
    Same ((seq A j).d + 2) (seq A n).h (seq A j).h := by
  induction n, hj using Nat.le_induction with
  | base => exact same_refl _ _
  | succ n hj ih =>
    exact ((step A n).preserve.weaken (Nat.add_le_add_right ((increase_d A).monotone hj) 2)).chain ih

/-- The diagonal coefficient has already stabilized by stage i. -/
def limit (A : ℕ → ℝ) : S := mk fun i => coeff i (seq A i).h

theorem stable (A : ℕ → ℝ) (j : ℕ) : Same ((seq A j).d + 2) (limit A) (seq A j).h := by
  intro i hi
  rw [limit, coeff_mk]
  rcases le_total j i with h | h
  · exact same_later A h i hi
  · have hd : i ≤ (seq A i).d := (increase_d A).id_le i
    exact (same_later A h i (by omega)).symm

theorem limit_tang (A : ℕ → ℝ) : Tang (limit A) :=
  (stable A 0).keep (seq A 0).tg (by omega)

theorem stable_words (A : ℕ → ℝ) (j : ℕ) (w : Word) :
    Same ((seq A j).d + 2) (run (limit A) w) (run (seq A j).h w) :=
  run_same (limit_tang A).1 (seq A j).tg.1 (stable A j) w

theorem finite_order (A : ℕ → ℝ) (w : Word) (hw : w ≠ []) :
    order (run (limit A) w - X) < ⊤ := by
  obtain ⟨i,hi,he⟩ := (step A w.length).locks w hw ((increase_len A).id_le w.length)
  apply lt_of_le_of_lt (PowerSeries.order_le i _) (ENat.coe_lt_top i)
  rw [map_sub, stable_words A (w.length+1) w i hi]
  exact sub_ne_zero.mpr he

/-- The chosen word has *exactly* degree d+1 as fixed point multiplicity. -/
theorem selected_order (A : ℕ → ℝ) (j : ℕ) :
    mult (generators (limit A)) (word (seq A j).t) = (seq A (j+1)).d + 1 := by
  let w := word (seq A j).t
  let k := (seq A (j+1)).d + 1
  have hp : w ≠ [] := List.length_pos_iff.mp (seq A j).positive
  have hs : Same k (run (limit A) w) X :=
    ((stable_words A (j+1) w).weaken (Nat.le_succ k)).chain (step A j).high
  obtain ⟨i,hi,he⟩ := (step A j).locks w hp le_rfl
  have hi' : coeff i (run (limit A) w - X) ≠ 0 := by
    rw [map_sub, stable_words A (j+1) w i hi]
    exact sub_ne_zero.mpr he
  unfold mult
  change (order (run (limit A) w - X)).toNat = k
  apply Nat.cast_injective (R := ENat)
  rw [coe_toNat_order (order_finite_iff_ne_zero.mp (finite_order A w hp))]
  apply le_antisymm
  · exact (PowerSeries.order_le i hi').trans (ENat.coe_le_coe.mpr (Nat.le_of_lt_succ hi))
  · exact nat_le_order _ _ (fun n hn => by rw [map_sub,hs n hn,sub_self])

/-- For a fixed truncation all sufficiently deep stage displacements vanish.
Backward application of the finite inverse estimate controls every earlier one. -/
theorem budgets (A : ℕ → ℝ) (n j : ℕ) :
    J (base (limit A) (seq A j).t-X) n ≤ (node A j).p := by
  suffices hh : ∀ i j : ℕ, n ≤ j+i →
      J (base (limit A) (seq A j).t-X) n ≤ (node A j).p by
    exact hh n j (by omega)
  intro i
  induction i with
  | zero =>
    intro j hj
    have hi : j ≤ (seq A j).d := (increase_d A).id_le j
    have hs := (stable_words A j _).chain (seq A j).zeroJet
    rw [base,J_zero_of_same (hs.weaken (show n ≤ (seq A j).d + 2 by omega))]
    exact (node A j).pos.le
  | succ i ih =>
    intro j hj
    let u := node A j
    let v := node A (j+1)
    have h : Link A j u v := step A j
    have hd : 0 < v.s.d := lt_of_le_of_lt (Nat.zero_le _) h.degree
    have st : Same (v.s.d+2) (base (limit A) u.s.t) (base v.s.h u.s.t) :=
      stable_words A (j+1) _
    have hs := (st.weaken (Nat.le_succ (v.s.d+1))).chain h.high
    have hc : ‖coeff (v.s.d+1) (base (limit A) u.s.t-X)‖ ≤ 8*v.p/16 := by
      rw [map_sub,st _ (Nat.lt_succ_self _),← map_sub]
      exact h.leading
    apply le_trans _ h.boundBudget
    apply inverse_bound (limit_tang A).1 u.s.t hd h.small hs hc
    rw [← h.shape,show 8*v.p/8 = v.p by ring]
    exact ih (j+1) (by omega)

theorem limit_bound (A : ℕ → ℝ) (n : ℕ) : J (limit A) n ≤ 2 := by
  have hh : base (limit A) (seq A 0).t = limit A := by
    change run (limit A) [false,true] = limit A
    rw [run_B (limit_tang A).1,run_L (limit_tang A).1,run_nil,
      inv_smul_smul₀ b0,comp_X_right]
  have h := budgets A n 0
  rw [hh] at h
  have h' : J (limit A-X) n ≤ 1 := h
  have h2 := J_add (limit A-X) X n
  rw [sub_add_cancel] at h2
  linarith [J_X n]

#print axioms limit_bound
end ArnoldGerms.Controlled
