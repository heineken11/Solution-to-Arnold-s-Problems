import GermsWords
import Mathlib.Tactic.IntervalCases

/-!
# Verified 8-jets for the illustrative length-54 word
The table stores integers after conjugating by dilation z ↦ 420z. The
coefficient of degree n in the new coordinates is 420^(n−1) times the
original. Every integer computation is checked by reduction in the kernel.
-/
noncomputable section
namespace ArnoldGerms.Jets
set_option maxHeartbeats 6000000
abbrev J := List ℤ
def atj (q : J) (i : ℕ) := q[i]?.getD 0

def sumR (f : ℕ → ℤ) := Nat.rec (motive := fun _ => ℤ) 0 (fun n a => a + f n)

def powJ (q : J) := Nat.rec (motive := fun _ => ℕ → ℤ)
    (fun n => if n = 0 then 1 else 0)
    (fun k a n => if k = 0 then atj q n else if n < k+1 then 0 else
      sumR (fun i => if atj q i = 0 then 0 else atj q i * a (n-i)) (n+1))

def compJ (p q : J) : J := (List.range 9).map fun n =>
  sumR (fun i => if atj p i = 0 then 0 else atj p i * powJ q i n) (n+1)
def p0 : J := [0,1,420,176400,148176000,103723200000,66216890880000,50865027494400000,40670065868544000000]
def p0c : J := [0,1,-210,44100,-18522000,6482700000,-2069277840000,794766054600000,-317734889598000000]
def p1 : J := [0,1,0,0,55566000,0,0,6175160712000000,2269371561660000000]
def p1c : J := [0,1,0,0,-6945750,0,0,96486886125000,-17729465325468750]
def p2 : J := [0,1,0,0,0,0,0,0,2127535839056250000]

def repJ (p q : J) : ℕ → J
  | 0 => q
  | k+1 => compJ p (repJ p q k)

open PowerSeries Finset
def Rep (f : S) (p : J) : Prop :=
  ∀ n < 9, coeff n f * 420^n = 420 * (atj p n : ℂ)

theorem isum (f : ℕ → ℤ) (n : ℕ) :
    (sumR f n : ℂ) = ∑ i ∈ range n, (f i : ℂ) := by
  induction n with
  | zero => change ((0:ℤ) : ℂ) = _; simp
  | succ n ih =>
    change ((sumR f n + f n : ℤ) : ℂ) = _
    rw [Int.cast_add,ih,sum_range_succ]

variable {f g : S} {p q : J} {n : ℕ}

theorem rep_pow (hg : Fix g) (hq : Rep g q) (hn : n < 9) (k : ℕ) :
    coeff n (g^k) * 420^n = 420^k * (powJ q k n : ℂ) := by
  induction k generalizing n with
  | zero =>
    change coeff n (g^0) * 420^n = 420^0 * ((if n = 0 then 1 else 0 : ℤ) : ℂ)
    by_cases h : n = 0 <;> simp [h,coeff_one]
  | succ k ih =>
    change _ = _ * ((if k = 0 then atj q n else if n < k+1 then 0 else
      sumR (fun i => if atj q i = 0 then 0 else atj q i * powJ q k (n-i)) (n+1) : ℤ) : ℂ)
    by_cases hk : k = 0
    · simpa [hk] using hq n hn
    rw [if_neg hk]
    by_cases h : n < k+1
    · rw [if_pos h,pow_high hg h]; simp
    rw [if_neg h,pow_succ' g,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i g * coeff j (g^k)),sum_mul,isum,mul_sum]
    apply sum_congr rfl
    intro i hi
    have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have h1 := hq i (by omega)
    have h2 := ih (n := n-i) (by omega)
    have he : (420:ℂ)^n = 420^i * 420^(n-i) := by
      rw [← pow_add,Nat.add_sub_of_le hle]
    have h3 : (if atj q i = 0 then 0 else atj q i * powJ q k (n-i)) =
        atj q i * powJ q k (n-i) := by split <;> simp_all only [zero_mul]
    rw [h3,Int.cast_mul,he,mul_mul_mul_comm,h1,h2,pow_succ']
    ring

theorem rep_comp (hg : Fix g) (hp : Rep f p) (hq : Rep g q) :
    Rep (comp f g) (compJ p q) := by
  intro n hn
  rw [comp,coeff_subst' hg.sub,finsum_eq_sum_of_support_subset _ (s := range (n+1))]
  · have hh : atj (compJ p q) n =
        sumR (fun i => if atj p i = 0 then 0 else atj p i * powJ q i n) (n+1) := by
      simp [atj,compJ,hn]
      rw [List.getElem_range]
    rw [hh,isum,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i hi
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    have h1 := hp i (by omega)
    have h2 := rep_pow hg hq hn i
    have h3 : (if atj p i = 0 then 0 else atj p i * powJ q i n) =
        atj p i * powJ q i n := by split <;> simp_all only [zero_mul]
    rw [smul_eq_mul,h3,Int.cast_mul,mul_assoc,h2,← mul_assoc,h1,mul_assoc]
  · intro i hi
    by_contra he
    have hji : n < i := Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr he))
    exact hi (by simp only [pow_high hg hji,smul_zero])

theorem rotated {h : S} {t : Word} (hh : Fix h) (hp : Rep (run h (word t)) p)
    (hc : ∀ i : Fin 9, (-2:ℤ)^i.val * atj q i.val = -2 * atj p i.val) :
    Rep (run h (true :: t)) q := by
  intro i hi
  have he := hp i hi
  rw [run_word hh] at he
  have hs : b^i * (atj q i : ℂ) = b * (atj p i : ℂ) := by
    unfold b
    exact_mod_cast hc ⟨i,hi⟩
  apply mul_left_cancel₀ (pow_ne_zero i b0)
  rw [run_L hh, coeff_smul, smul_eq_mul]
  calc
    _ = b * (coeff i (run h t) * b^i * 420^i) := by ring
    _ = _ := by rw [he,mul_left_comm b,← hs,mul_left_comm]

theorem repeated {h : S} {t : Word} (hh : Fix h)
    (hp : Rep (run h (true :: t)) p) (hq : Rep (run h (word t)) q) (k : ℕ) :
    Rep (run h (copies (true :: t) k ++ word t)) (repJ p q k) := by
  induction k with
  | zero => exact hq
  | succ k ih =>
    rw [copies,List.append_assoc,run_append hh,repJ]
    exact rep_comp (run_fix hh _) hp ih

def h : S := PowerSeries.mk fun i =>
  ([0,1,1,1,2,10/3,76/15,139/15,5557/315] : List ℂ)[i]?.getD 0
def t0 : Word := [false]
def t1 : Word := next t0 1
def t2 : Word := next t1 3

theorem hz : Fix h := by rw [Fix,← coeff_zero_eq_constantCoeff_apply]; simp [h]

theorem initial : run h (word t0) = h := by
  change run h [false,true] = h
  rw [run_B hz,run_L hz,run_nil,inv_smul_smul₀ b0,comp_X_right]

theorem rep0 : Rep (run h (word t0)) p0 := by
  rw [initial]
  intro n hn
  interval_cases n <;> norm_num [h,p0,atj]

theorem calc1 : repJ p0c p0 2 = p1 := by decide +kernel
theorem calc2 : repJ p1c p1 8 = p2 := by decide +kernel

theorem rep1 : Rep (run h (word t1)) p1 := by
  rw [t1,next_word,← calc1]
  exact repeated hz (rotated hz rep0 (q := p0c) (by decide +kernel)) rep0 2

theorem rep2 : Rep (run h (word t2)) p2 := by
  rw [t2,next_word,← calc2]
  exact repeated hz (rotated hz rep1 (q := p1c) (by decide +kernel)) rep1 8

theorem first_term (hp : Rep f p) {k : ℕ} (hk : k < 9)
    (hl : ∀ i : Fin k, atj p i.val = if i.val = 1 then 1 else 0)
    {c : ℂ} (hv : (420:ℂ) * atj p k = c * 420^k) (hk' : k ≠ 1) :
    Same k f X ∧ coeff k (f-X) = c := by
  constructor
  · intro i hi
    have he := hp i (hi.trans hk)
    have hh : atj p i = if i = 1 then 1 else 0 := hl ⟨i,hi⟩
    rw [hh] at he
    rw [coeff_X]
    apply mul_right_cancel₀ (pow_ne_zero i (by norm_num : (420:ℂ) ≠ 0))
    rw [he]
    split <;> simp_all only [Int.cast_zero,Int.cast_one,zero_mul,mul_zero,
      one_mul,mul_one,pow_one,if_true,if_false]
  · rw [map_sub,coeff_X,if_neg hk',sub_zero]
    exact mul_right_cancel₀ (pow_ne_zero k (by norm_num : (420:ℂ) ≠ 0)) ((hp k hk).trans hv)

theorem example_mod_X9 :
    word t0 = [false,true] ∧ word t1 = [true,false,true,false,false,true] ∧
    (word t1).length = 6 ∧ (word t2).length = 54 ∧
    (Same 2 (run h (word t0)) X ∧ coeff 2 (run h (word t0) - X) = 1) ∧
    (Same 4 (run h (word t1)) X ∧ coeff 4 (run h (word t1) - X) = 3/4) ∧
    (Same 8 (run h (word t2)) X ∧ coeff 8 (run h (word t2) - X) = 945/1024) :=
  ⟨rfl,rfl,rfl,rfl,
    first_term rep0 (by decide) (by decide +kernel) (by norm_num [atj,p0]) (by decide),
    first_term rep1 (by decide) (by decide +kernel) (by norm_num [atj,p1]) (by decide),
    first_term rep2 (by decide) (by decide +kernel) (by norm_num [atj,p2]) (by decide)⟩

#print axioms calc1
#print axioms calc2
#print axioms example_mod_X9
end ArnoldGerms.Jets
