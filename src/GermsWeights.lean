import GermsCore

/-! The resonances and the nonvanishing estimate for positive words. -/
set_option maxHeartbeats 600000
noncomputable section
namespace ArnoldGerms

abbrev Word := List Bool
def b : ℂ := -2
theorem b0 : b ≠ 0 := by norm_num [b]

/-- Words are written outermost first. The outer generator is L for true and B for false. -/
def excess : Word → ℤ
  | [] => 0
  | true :: w => excess w + 1
  | false :: w => excess w - 1

/-- Exponents seen at the occurrences of the perturbed series. -/
def events : Word → List ℤ
  | [] => []
  | true :: w => events w
  | false :: w => (excess w - 1) :: events w

def weight (d : ℕ) (w : Word) : ℂ := ((events w).map fun i => (b^i)^d).sum

theorem events_le (w : Word) : (events w).length ≤ w.length := by
  induction w with
  | nil => simp [events]
  | cons a w ih => cases a <;> simp only [events,List.length_cons] <;> omega

theorem weight_cons (d : ℕ) (w : Word) :
    weight d (false :: w) = (b^(excess w - 1))^d + weight d w := by
  simp [weight, events]

theorem excess_append (w v : Word) : excess (w ++ v) = excess w + excess v := by
  induction w with
  | nil => simp [excess]
  | cons a w ih =>
    cases a <;> simp only [List.cons_append,excess,ih] <;> omega

theorem weight_append (d : ℕ) (w v : Word) :
    weight d (w ++ v) = (b ^ (excess v))^d * weight d w + weight d v := by
  induction w with
  | nil => simp [weight, events]
  | cons a w ih =>
    cases a
    · rw [List.cons_append, weight_cons, weight_cons, ih, excess_append,
        show excess w + excess v - 1 = excess v + (excess w - 1) by omega,
        zpow_add₀ b0, mul_pow]
      ring
    · exact ih

theorem weight_shift (d : ℕ) (l : List ℤ) (m : ℤ) (hm : ∀ a ∈ l, m ≤ a) :
    ∃ k : ℤ, (l.map fun i => (b^i)^d).sum =
      (b^m)^d * ((l.count m : ℂ) + b^d * k) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨k,hk⟩ := ih (fun i hi => hm i (List.mem_cons_of_mem _ hi))
    have ha := hm a List.mem_cons_self
    by_cases h : a = m
    · subst a
      refine ⟨k, ?_⟩
      rw [List.map_cons, List.sum_cons, hk, List.count_cons]
      simp only [beq_self_eq_true, if_true, Nat.cast_add, Nat.cast_one]
      ring
    · let j := (a-m-1).toNat
      have hj : a = m + 1 + (j:ℤ) := by unfold j; omega
      refine ⟨k + ((-2:ℤ)^j)^d, ?_⟩
      rw [List.map_cons, List.sum_cons, hk, List.count_cons,
        if_neg (by simp [h]), Nat.add_zero]
      rw [hj,zpow_add₀ b0,zpow_add₀ b0,zpow_one,zpow_natCast,mul_pow,mul_pow]
      push_cast
      unfold b
      ring

theorem weight_ne (d : ℕ) (w : Word) (h : events w ≠ []) (hs : w.length < 2 ^ d) :
    weight d w ≠ 0 := by
  obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp (mt List.min?_eq_none_iff.mp h)
  obtain ⟨hm1,hm2⟩ := List.min?_eq_some_iff.mp hm
  obtain ⟨k,hk⟩ := weight_shift d _ m hm2
  unfold weight
  rw [hk]
  apply mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ b0))
  intro e
  have eh : ((events w).count m : ℤ) + (-2:ℤ)^d * k = 0 := by
    apply Int.cast_injective (α := ℂ)
    unfold b at e
    push_cast
    exact e
  have hd : (-2:ℤ)^d ∣ ((events w).count m : ℤ) :=
    ⟨-k, by linarith⟩
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast, Int.natAbs_pow, show (-2:ℤ).natAbs = 2 from rfl] at hd'
  exact (not_le_of_gt hs) ((Nat.le_of_dvd (List.count_pos_iff.mpr hm1) hd').trans
    (List.count_le_length.trans (events_le w)))

def copies (w : Word) : ℕ → Word
  | 0 => []
  | n+1 => w ++ copies w n

theorem excess_copies (w : Word) (hw : excess w = 0) (n : ℕ) :
    excess (copies w n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, excess_append, hw, ih, add_zero]

theorem length_copies (w : Word) (n : ℕ) : (copies w n).length = n * w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem weight_copies (w : Word) (hw : excess w = 0) (n d : ℕ) :
    weight d (copies w n) = n * weight d w := by
  induction n with
  | zero => simp [copies,weight,events]
  | succ n ih =>
    rw [copies,weight_append,excess_copies w hw,ih,zpow_zero,one_pow,Nat.cast_succ]
    ring

/-- A word held in the induction state is 'tail ++ [true]'. -/
def word (tail : Word) := tail ++ [true]
def next (tail : Word) (d : ℕ) := copies (true :: tail) (2^d) ++ tail

theorem next_word (tail : Word) (d : ℕ) :
    word (next tail d) = copies (true :: tail) (2^d) ++ word tail := by
  simp [word, next]

theorem grow_length (tail : Word) (d : ℕ) :
    (word (next tail d)).length = (1 + 2^d) * (word tail).length := by
  rw [next_word, List.length_append, length_copies]
  simp only [word, List.length_append, List.length_cons, List.length_nil]
  ring

theorem grow_longer (tail : Word) (d : ℕ) :
    (word tail).length < (word (next tail d)).length := by
  rw [grow_length,add_mul,one_mul]
  have h : 0 < (word tail).length := by simp [word]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pow_pos (by decide)) h)

def Live (tail : Word) (d : ℕ) : Prop :=
  excess tail = -1 ∧ ∀ r > d, weight r (word tail) ≠ 0

theorem grow_live {tail : Word} {d r : ℕ} (h : Live tail d) (hd : d < r) :
    Live (next tail r) r := by
  have h0 : excess (true :: tail) = 0 := by rw [excess,h.1]; norm_num
  have h1 : excess (word tail) = 0 := by
    rw [word,excess_append,h.1,excess,excess]
    norm_num
  refine ⟨by rw [next,excess_append,excess_copies _ h0,h.1,zero_add], ?_⟩
  intro i hi
  have hwt : weight i (word tail) = b^i * weight i tail := by
    rw [word,weight_append]
    simp [excess,weight,events]
  have hw : weight i tail ≠ 0 := by
    intro he
    exact h.2 i (hd.trans hi) (by rw [hwt,he,mul_zero])
  have hnr : (2:ℂ)^r + b^i ≠ 0 := by
    intro he
    have eq : (2:ℤ)^r + (-2:ℤ)^i = 0 := by
      apply Int.cast_injective (α := ℂ)
      unfold b at he
      push_cast
      exact he
    have hh := congrArg Int.natAbs (show (2:ℤ)^r = -((-2:ℤ)^i) by linarith)
    rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_pow] at hh
    exact (ne_of_lt hi) ((pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective hh)
  rw [next_word, weight_append, h1, zpow_zero, one_pow, one_mul, weight_copies _ h0,
      hwt, show weight i (true :: tail) = weight i tail from rfl, Nat.cast_pow, Nat.cast_ofNat,
      ← add_mul]
  exact mul_ne_zero hnr hw

theorem first_live : Live [false] 0 := by
  refine ⟨rfl, ?_⟩
  intro r _
  simp [word, weight, events, excess]

#print axioms weight_ne
#print axioms grow_live
end ArnoldGerms
