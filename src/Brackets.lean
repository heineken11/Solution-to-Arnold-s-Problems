import BracketSeries

/-! The length counts leaves and the order is the order of the actual
analytic coefficient. Bracket words with zero coefficient are never used. -/
noncomputable section
namespace ArnoldBracket
open Filter Topology

inductive Word
  | one | two | seed
  | join (a b : Word)

def Word.size : Word → ℕ
  | .join a b => a.size + b.size
  | _ => 1

def Word.run (g : FieldFn) : Word → FieldFn
  | .one => mono 1 1
  | .two => mono 1 2
  | .seed => g
  | .join a b => br (a.run g) (b.run g)

lemma Word.an {g : FieldFn} (hg : AnalyticAt ℂ g 0) (w : Word) :
    AnalyticAt ℂ (w.run g) 0 := by
  induction w with
  | one => exact mono_an _ _
  | two => exact mono_an _ _
  | seed => exact hg
  | join a b ha hb => exact (ha.fun_mul hb.deriv).fun_sub (hb.fun_mul ha.deriv)

theorem gen (g : FieldFn) (s : ℕ) (hs : 2 ≤ s) :
    ∃ (w : Word) (c : ℂ), w.size = s-1 ∧ c ≠ 0 ∧ w.run g = mono c s := by
  induction s,hs using Nat.le_induction with
  | base => exact ⟨.two,1,rfl,one_ne_zero,rfl⟩
  | succ n hn ih =>
    obtain ⟨w,c,hw,hc,he⟩ := ih
    refine ⟨.join .one w, 1*c*((n:ℂ)-1),?_,?_,?_⟩
    · simp only [Word.size,hw]; omega
    · have h1 : (n:ℂ) ≠ 1 := by exact_mod_cast (show n ≠ 1 by omega)
      exact mul_ne_zero (mul_ne_zero one_ne_zero hc) (sub_ne_zero.mpr h1)
    · rw [Word.run,Word.run,he,mono_br, Nat.cast_one, Nat.add_comm]

structure Stage where
  m : ℕ
  S : ℕ
  len : ℕ

def after (A : ℕ → ℝ) (j : ℕ) (s : Stage) : Stage :=
  let n := (s.m + s.S - 1) + s.len
  ⟨s.m + Nat.ceil (((j:ℝ)+1)*(1+A n)) + 1, s.S + (s.m+s.S), n⟩

def seq (A : ℕ → ℝ) : ℕ → Stage
  | 0 => ⟨3,0,1⟩
  | j+1 => after A j (seq A j)

def indices (A : ℕ → ℝ) (j : ℕ) := (seq A j).m

theorem growth (A : ℕ → ℝ) : StrictMono (indices A) := by
  apply strictMono_nat_of_lt_succ; intro j
  simp only [indices,seq,after]
  omega

lemma baseline (A : ℕ → ℝ) (j : ℕ) : 3 ≤ (seq A j).m :=
  (growth A).monotone (Nat.zero_le j)

lemma len_strict (A : ℕ → ℝ) : StrictMono (fun j => (seq A j).len) := by
  apply strictMono_nat_of_lt_succ; intro j
  have := baseline A j
  simp only [seq,after]; omega

def generator (A : ℕ → ℝ) := sparse (indices A) 0

lemma iteration (A : ℕ → ℝ) (j : ℕ) :
    ∃ (w : Word) (F : ℕ → FieldFn), w.size = (seq A j).len ∧
      Tails (indices A) j (seq A j).S F ∧ w.run (generator A) =ᶠ[𝓝 0] F j := by
  induction j with
  | zero => exact ⟨.seed,_,rfl,sparse_tails (growth A),EventuallyEq.rfl⟩
  | succ j ih =>
    obtain ⟨w,F,hw,hF,he⟩ := ih
    let s := indices A j + (seq A j).S
    obtain ⟨v,c,hv,hc,hcv⟩ := gen (generator A) s (by
      have := baseline A j; unfold s indices; omega)
    refine ⟨.join v w, _,?_,hF.next (growth A) hc,?_⟩
    · rw [Word.size, hw, hv]; rfl
    · rw [Word.run,hcv]
      refine EventuallyEq.trans ?_ (hF.kill c)
      filter_upwards [he,he.deriv] with z hz hd
      simp only [br,hz,hd,s]

lemma order_word (A : ℕ → ℝ) (j : ℕ) :
    ∃ w : Word, w.size = (seq A j).len ∧
    analyticOrderAt (w.run (generator A)) 0 = ↑((seq A j).m+(seq A j).S+1) := by
  obtain ⟨w,F,hw,hF,he⟩ := iteration A j
  exact ⟨w,hw,(analyticOrderAt_congr he).trans (hF.order (growth A))⟩

theorem analytic_brackets (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) :
    ∃ (g : FieldFn) (w : ℕ → Word) (k : ℕ → ℕ),
      AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ StrictMono (fun j => (w j).size) ∧
      (∀ j, AnalyticAt ℂ ((w j).run g) 0 ∧
        analyticOrderAt ((w j).run g) 0 = ↑(k j)) ∧
      Tendsto (fun j => (k j : ℝ) / (1 + A (w j).size)) atTop atTop := by
  choose w hw hk using order_word A
  have h := (sparse_tails (growth A)).vanish 0 le_rfl
  have ha : AnalyticAt ℂ (generator A) 0 := h.an
  refine ⟨generator A, fun j => w (j+1), fun j => (seq A (j+1)).m+(seq A (j+1)).S+1,
    ha,?_,?_,fun j => ⟨Word.an ha _,hk _⟩,?_⟩
  · obtain ⟨f,_,he⟩ := h
    simpa [generator] using he.eq_of_nhds
  · intro i j hij
    simp only [hw]
    exact len_strict A (Nat.succ_lt_succ hij)
  · apply tendsto_atTop.mpr
    intro b
    obtain ⟨n,hn⟩ := exists_nat_gt b
    apply eventually_atTop.mpr
    refine ⟨n,?_⟩
    intro j hj
    rw [hw]
    let N := (seq A (j+1)).len
    have hp : 0 < 1 + A N := by linarith [hA N]
    apply (le_div_iff₀ hp).mpr
    have hbj : b ≤ (j:ℝ)+1 := by linarith [show (n:ℝ) ≤ j from Nat.cast_le.mpr hj]
    apply le_trans (mul_le_mul_of_nonneg_right hbj hp.le)
    apply le_trans (Nat.le_ceil _)
    apply Nat.cast_le.mpr
    unfold N
    simp only [seq,after]
    omega

#print axioms analytic_brackets
end ArnoldBracket
