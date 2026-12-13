import FlowPeriods
import TimesAxis

/-! # Exact least periods on all periodic orbits -/
noncomputable section
namespace Arnold1996
open scoped Real

def returns (p : ℝ × ℂ) : Set ℝ := {t | 0 < t ∧ phi t p = p}

theorem least_return {p : ℝ × ℂ} (hz : p.2 ≠ 0)
    (hh : ∃ k : ℤ, p.1 = k + (1/2 : ℝ)) :
    IsLeast (returns p) (1/|p.1|) ∧ 1/|p.1| ≤ 2 ∧
      (1/|p.1| = 2 ↔ p.1 = 1/2 ∨ p.1 = -(1/2)) := by
  obtain ⟨k,hk⟩ := hh
  have hc : Real.cos (π*p.1) = 0 := by
    refine Real.cos_eq_zero_iff.mpr ⟨k,?_⟩
    rw [hk]; ring
  have ha : 1/2 ≤ |p.1| := by
    rcases le_or_gt 0 k with h|h
    · have h' : (0:ℝ) ≤ k := by exact_mod_cast h
      exact (show 1/2 ≤ p.1 by linarith).trans (le_abs_self _)
    · have h' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      exact (show 1/2 ≤ -p.1 by linarith).trans (neg_le_abs _)
  have hp : 0 < |p.1| := by linarith
  have hn := abs_pos.mp hp
  refine ⟨⟨⟨one_div_pos.mpr hp,(period_data hz _).mpr ⟨by rw [hc,mul_zero],?_⟩⟩,?_⟩,
    (div_le_iff₀ hp).mpr (by linarith),?_⟩
  · rcases hn.lt_or_gt with h|h
    · exact ⟨-1, by rw [abs_of_neg h]; push_cast; field_simp⟩
    · exact ⟨1, by rw [abs_of_pos h]; push_cast; field_simp⟩
  · rintro t ⟨ht,he⟩
    obtain ⟨j,hj⟩ := ((period_data hz t).mp he).2
    have hj0 : j ≠ 0 := by
      intro h
      rw [h,Int.cast_zero] at hj
      exact mul_ne_zero ht.ne' hn hj
    have hj1 : 1 ≤ |(j:ℝ)| := by exact_mod_cast (show 1 ≤ |j| by have := abs_pos.mpr hj0; omega)
    rw [← hj,abs_mul,abs_of_pos ht] at hj1
    exact (div_le_iff₀ hp).mpr hj1
  · rw [div_eq_iff hp.ne']
    constructor
    · intro he
      rcases le_total 0 p.1 with h|h
      · rw [abs_of_nonneg h] at he; left; linarith
      · rw [abs_of_nonpos h] at he; right; linarith
    · rintro (he|he) <;> rw [he] <;> norm_num

theorem periodic_exactly_half_integer {p : ℝ × ℂ} (hz : p.2 ≠ 0) :
    (returns p).Nonempty ↔ ∃ k : ℤ, p.1 = k + (1/2 : ℝ) := by
  constructor
  · rintro ⟨t,ht,he⟩
    exact Sample.root_half ((mul_eq_zero.mp ((period_data hz t).mp he).1).resolve_left ht.ne')
  · intro h
    exact ⟨_,(least_return hz h).1.1⟩

#print axioms least_return
#print axioms periodic_exactly_half_integer
end Arnold1996
