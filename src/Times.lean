import TimesAngle
import TimesOdd
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Lemmas

/-! # Arnold 1996–21. Exact classification of reversible observation times

For each real time t, the following are equivalent.
* A homeomorphism reverses the time-t map.
* A real-analytic involution reverses it.
* t is rational with odd reduced denominator.

The necessity argument uses dynamics on a single closed strip and a lifted phase.
-/

noncomputable section
namespace Arnold1996

def TopReversible (t : ℝ) : Prop := ∃ H : (ℝ × ℂ) ≃ₜ (ℝ × ℂ), Sample.Rev t H

theorem odd_int_cast (n : ℕ) : Odd (n : ℤ) ↔ Odd n := by
  rw [Int.odd_iff, Nat.odd_iff]
  omega

theorem oddTimes_iff_rat (t : ℝ) :
    OddTimes t ↔ ∃ r : ℚ, (r : ℝ) = t ∧ Odd r.den := by
  constructor
  · rintro ⟨q,hq,k,hk⟩
    refine ⟨Rat.divInt k q,?_,?_⟩
    · have hq0 : q ≠ 0 := by rw [Int.odd_iff] at hq; omega
      rw [Rat.cast_divInt, div_eq_iff (by exact_mod_cast hq0), mul_comm]
      exact hk.symm
    · obtain ⟨m,hm⟩ := Rat.den_dvd k q
      rw [hm, Int.odd_mul] at hq
      exact (odd_int_cast _).mp hq.1
  · rintro ⟨r,rfl,hr⟩
    refine ⟨r.den,(odd_int_cast _).mpr hr,r.num,?_⟩
    rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]

theorem oddTimes_necessary {t : ℝ} (h : TopReversible t) : OddTimes t := by
  obtain ⟨H,h⟩ := h
  rcases lt_trichotomy t 0 with ht|ht|ht
  · obtain ⟨q,hq,k,hk⟩ := Sample.necessary (Sample.rev_neg h) (neg_pos.mpr ht)
    exact ⟨q,hq,-k,by rw [Int.cast_neg, ← hk]; ring⟩
  · subst t
    exact ⟨1,by exact ⟨0,by norm_num⟩,0,by norm_num⟩
  · exact Sample.necessary h ht

theorem analytic_reverser_homeo {t : ℝ} (h : HasReverser t) : TopReversible t := by
  obtain ⟨R,_,hs,hi,hr⟩ := h
  exact ⟨{ toEquiv := hi.toPerm R, continuous_toFun := hs.continuous,
           continuous_invFun := hs.continuous }, hr⟩

theorem oddTimes_sufficient {t : ℝ} (h : OddTimes t) : HasReverser t := by
  obtain ⟨q,hq,hk⟩ := h
  exact reversible_odd_times hq hk

theorem reversible_classification (t : ℝ) :
    (TopReversible t ↔ HasReverser t) ∧
    (TopReversible t ↔ ∃ r : ℚ, (r : ℝ) = t ∧ Odd r.den) := by
  refine ⟨⟨fun h => oddTimes_sufficient (oddTimes_necessary h), analytic_reverser_homeo⟩,?_⟩
  rw [← oddTimes_iff_rat]
  exact ⟨oddTimes_necessary, fun h => analytic_reverser_homeo (oddTimes_sufficient h)⟩

#print axioms reversible_classification
end Arnold1996
