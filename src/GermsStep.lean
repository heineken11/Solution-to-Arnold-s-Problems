import GermsWords
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Real.Archimedean

/-! Inductive construction in the formal category. No analytic inverse theorem
is needed here. We solve every nonresonant coefficient by linear algebra. -/
set_option maxHeartbeats 600000
noncomputable section
namespace ArnoldGerms
open PowerSeries

variable {h g : S} {k d r : ℕ}

theorem Same.chain {f : S} (ha : Same k h g) (hb : Same k g f) : Same k h f :=
  fun i hi => (ha i hi).trans (hb i hi)

theorem Same.keep (ha : Same k h g) (hg : Tang g) (hk : 1 < k) : Tang h := by
  refine ⟨?_, (ha 1 hk).trans hg.2⟩
  rw [Fix,← coeff_zero_eq_constantCoeff_apply,ha 0 (by omega),
    coeff_zero_eq_constantCoeff_apply]
  exact hg.1

def bump (h : S) (d : ℕ) (c : ℂ) : S := h + monomial (d+1) c

theorem bump_same (h : S) (d : ℕ) (c : ℂ) : Same (d+1) (bump h d c) h := by
  intro i hi
  rw [bump, map_add, coeff_monomial, if_neg (ne_of_lt hi), add_zero]

def factor (w : Word) (d : ℕ) : ℂ := b^(excess w) * weight d w

theorem bump_change (hh : Tang h) (hd : 0 < d) (c : ℂ) (w : Word) :
    coeff (d+1) (run (bump h d c) w) = coeff (d+1) (run h w) + c * factor w d := by
  have hs := bump_same h d c
  have e := run_change (hs.keep hh (Nat.succ_lt_succ hd)) hh hs w
  rw [show coeff (d+1) (bump h d c) = coeff (d+1) h + c by
        rw [bump,map_add,coeff_monomial_same], add_sub_cancel_left,mul_assoc] at e
  exact sub_eq_iff_eq_add'.mp e

/-- Fill all missing coefficients until the chosen resonance degree. -/
theorem fill (hh : Tang h) {t : Word} (hl : Live t d)
    (hs : Same (d+2) (run h (word t)) X) (hr : d < r) :
    ∃ g : S, Tang g ∧ Same (d+2) g h ∧ Same (r+1) (run g (word t)) X := by
  change d + 1 ≤ r at hr
  induction r, hr using Nat.le_induction with
  | base => exact ⟨h,hh,same_refl _ _,hs⟩
  | succ r hr ih =>
    obtain ⟨g,hg,hgh,hw⟩ := ih
    let w := word t
    let c := (coeff (r+1) (X : S) - coeff (r+1) (run g w)) / factor w r
    have hf : factor w r ≠ 0 := mul_ne_zero (zpow_ne_zero _ b0) (hl.2 _ hr)
    have hgs := bump_same g r c
    have ht := hgs.keep hg (by omega)
    refine ⟨bump g r c, ht, (hgs.weaken (by omega)).chain hgh, ?_⟩
    rw [same_succ_iff]
    refine ⟨(run_same ht.1 hg.1 hgs _).chain hw, ?_⟩
    rw [bump_change hg (by omega)]
    unfold c
    rw [div_mul_cancel₀ _ hf]
    ring

/-- A nonzero discrepancy in a jet below k. -/
def Locked (k : ℕ) (f : S) : Prop :=
  ∃ i < k, coeff i f ≠ coeff i (X : S)

/-- Avoid finitely many forbidden coefficient values simultaneously. -/
theorem lock_short (hh : Tang h) (m : ℕ) (hd : m < d) :
    ∃ c : ℂ, ∀ w : Word, w ≠ [] → w.length ≤ m →
      Locked (d+2) (run (bump h d c) w) := by
  let root : Word → ℂ := fun w =>
    (coeff (d+1) (X : S) - coeff (d+1) (run h w)) / factor w d
  letI : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
  obtain ⟨c,hc⟩ := ((List.finite_length_le Bool m).image root).exists_notMem
  refine ⟨c, ?_⟩
  intro w hw hlen
  by_cases h0 : events w = []
  · have hb := (bump_same h d c).keep hh (by omega)
    exact ⟨1, by omega, pure_ne hb.1 w h0 hw⟩
  have hne : factor w d ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ b0) (weight_ne _ _ h0
      ((hlen.trans_lt hd).trans Nat.lt_two_pow_self))
  refine ⟨d+1, Nat.lt_succ_self _, ?_⟩
  intro he
  rw [bump_change hh (by omega)] at he
  apply hc
  refine ⟨w,hlen,?_⟩
  unfold root
  rw [div_eq_iff hne]
  exact (sub_eq_iff_eq_add'.mpr he.symm)

structure Stage where
  h : S
  t : Word
  d : ℕ
  tg : Tang h
  live : Live t d
  zeroJet : Same (d+2) (run h (word t)) X

def start : Stage where
  h := X
  t := [false]
  d := 0
  tg := tangX
  live := first_live
  zeroJet := by
    have ht : Tang (run X (word [false])) := by
      refine ⟨run_fix fixX _, ?_⟩
      rw [run_linear tangX,show excess (word [false]) = 0 from rfl, zpow_zero]
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_X]
      exact ht.1
    · rw [coeff_one_X]
      exact ht.2

def Stage.len (s : Stage) : ℕ := (word s.t).length
theorem Stage.positive (s : Stage) : 0 < s.len := by simp [Stage.len,word]

/-- At each step a new resonance kills a longer word through a larger jet.
All words up to the old length are permanently distinguished from the identity. -/
structure Connect (A : ℕ → ℝ) (j : ℕ) (s u : Stage) : Prop where
  degree : s.d < u.d
  length : s.len < u.len
  bound : ((j:ℝ) + 1) * (1 + A s.len) < (u.d : ℝ)
  preserve : Same (s.d+2) u.h s.h
  high : Same (u.d+1) (run u.h (word s.t)) X
  locks : ∀ w : Word, w ≠ [] → w.length ≤ s.len → Locked (u.d+2) (run u.h w)

theorem extend (A : ℕ → ℝ) (j : ℕ) (s : Stage) : ∃ u, Connect A j s u := by
  obtain ⟨N,hN⟩ := exists_nat_gt (((j:ℝ)+1) * (1 + A s.len))
  let r := 2 * (s.d + s.len + N) + 1
  have hodd : Odd r := ⟨_,rfl⟩
  have hrd : s.d < r := by unfold r; omega
  have hrm : s.len < r := by unfold r; omega
  have hrN : N < r := by unfold r; omega
  obtain ⟨g,hg,hgh,hw⟩ := fill s.tg s.live s.zeroJet hrd
  obtain ⟨c,hc⟩ := lock_short hg s.len hrm
  have hs := bump_same g r c
  have ht := hs.keep hg (by omega)
  have he := (run_same ht.1 hg.1 hs _).chain hw
  refine ⟨⟨bump g r c, next s.t r, r, ht, grow_live s.live hrd, kill ht.1 s.t hodd he⟩,
    hrd, grow_longer s.t r, hN.trans (Nat.cast_lt.mpr hrN),
    (hs.weaken (by omega)).chain hgh, he, hc⟩

#print axioms extend
end ArnoldGerms
