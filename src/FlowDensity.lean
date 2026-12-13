import Flow
import TimesOdd
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Dense reversible times and rigidity of a fixed conjugacy -/
noncomputable section
namespace Arnold1996
open Filter Set
open scoped Real Topology

def oddGroup : AddSubgroup ℝ where
  carrier := {t | OddTimes t}
  zero_mem' := ⟨1, ⟨0, by norm_num⟩, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨q,hq,k,hk⟩ ⟨r,hr,l,hl⟩
    refine ⟨q*r,hq.mul hr,r*k+q*l,?_⟩
    push_cast
    rw [← hk, ← hl]
    ring
  neg_mem' := by
    rintro a ⟨q,hq,k,hk⟩
    exact ⟨q,hq,-k, by rw [mul_neg, hk, Int.cast_neg]⟩

theorem oddGroup_dense : Dense (oddGroup : Set ℝ) := by
  apply oddGroup.dense_of_not_isolated_zero
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let q : ℤ := 2*n+1
  have hp : 0 < (q : ℝ) := by unfold q; push_cast; positivity
  refine ⟨1 / (q : ℝ), ⟨q,⟨n,rfl⟩,1,by rw [mul_one_div, div_self hp.ne', Int.cast_one]⟩,
    by positivity, ?_⟩
  apply lt_of_le_of_lt _ hn
  apply one_div_le_one_div_of_le (by positivity)
  unfold q
  push_cast
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem oddGroup_proper : (1 / 2 : ℝ) ∉ oddGroup := by
  rintro ⟨q,⟨n,hq⟩,k,hk⟩
  have he : q = 2*k := by
    have hv : (q : ℝ) = 2 * k := by linarith
    exact_mod_cast hv
  omega

def reverseGroup (H : ℝ × ℂ → ℝ × ℂ) : AddSubgroup ℝ where
  carrier := {t | ∀ p, H (phi t p) = phi (-t) (H p)}
  zero_mem' := fun p => by simp
  add_mem' := by
    intro s t hs ht p
    rw [phi_add, hs, ht, neg_add, phi_add]
  neg_mem' := by
    intro s hs p
    have h := hs (phi (-s) p)
    rw [← phi_add, add_neg_cancel, phi_zero] at h
    rw [neg_neg, h, ← phi_add, add_neg_cancel, phi_zero]

theorem fixed_reverser_dense (H : ℝ × ℂ → ℝ × ℂ) (hc : Continuous H)
    (hd : Dense (reverseGroup H : Set ℝ)) : ReversesFlow H := by
  intro t p
  let T := {s : ℝ | H (phi s p) = phi (-s) (H p)}
  have hflow (x : ℝ × ℂ) : Continuous (fun s : ℝ => phi s x) :=
    continuous_iff_continuousAt.mpr fun s => (solves_field x s).continuousAt
  have hT : IsClosed T :=
    isClosed_eq (hc.comp (hflow p)) ((hflow (H p)).comp continuous_neg)
  have hsub : (reverseGroup H : Set ℝ) ⊆ T := fun _ h => h p
  exact closure_minimal hsub hT (hd t)

theorem no_fixed_small_reverser (H : ℝ × ℂ → ℝ × ℂ)
    (hc : Continuous H) (hi : Function.Injective H) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧
       ∀ p, H (phi t p) = phi (-t) (H p)) := by
  intro h
  apply no_continuous_reverser H hc hi
  apply fixed_reverser_dense H hc
  apply (reverseGroup H).dense_of_not_isolated_zero
  intro ε hε
  obtain ⟨t,ht,ht',hp⟩ := h ε hε
  exact ⟨t,hp,ht,ht'⟩

#print axioms oddGroup_dense
#print axioms oddGroup_proper
#print axioms no_fixed_small_reverser
end Arnold1996
