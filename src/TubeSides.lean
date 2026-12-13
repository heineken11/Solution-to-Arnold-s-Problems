import TubeVolume

/-! A common polynomial for both sides of any hyperplane. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set MvPolynomial

/-- Cut with the reversed inequality. -/
def upperVolume (e : ℝ) (v : Input) : ℝ :=
  volume.real (tube e ∩ {w | v 5 ≤ normalDot v w.1 w.2})

lemma upper_eq_reverse (e : ℝ) (v : Input) : upperVolume e v = cutVolume e (-v) := by
  unfold upperVolume cutVolume sectionSet
  congr 1
  ext w
  simp only [mem_inter_iff, mem_setOf_eq, normalDot, Pi.neg_apply, neg_mul, ← neg_add,
    neg_le_neg_iff]

lemma W_neg (v : Input) : eval (-v) W = eval v W := by
  simp only [W, U, map_add, map_pow, eval_X, Pi.neg_apply, neg_sq]

lemma A_neg (v : Input) : normalA (-v) = normalA v := by
  rw [normalA, W_neg, normalA]
  simp only [U, map_add, map_pow, eval_X, Pi.neg_apply, neg_sq]

lemma offset_neg (v : Input) : offset (-v) = -offset v := by
  rw [offset, W_neg, offset, Pi.neg_apply, neg_div]

lemma upper_reduction {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (v : Input) (hw : 0 < eval v W) (ha : 0 < normalA v) :
    upperVolume e v = reduced e (normalA v) (-offset v) := by
  rw [upper_eq_reverse, volume_reduction he he1 (-v) (by rwa [W_neg]) (by rwa [A_neg]),
    A_neg, offset_neg]

/-- Joint algebraicity in the five normal coefficients, offset and volume.
The seventh input slot is replaced by the corresponding volume. -/
def AlgebraicCuts (e : ℝ) : Prop :=
  ∃ Q : Raw, Q ≠ 0 ∧ ∀ v : Input, 0 < eval v W →
    eval (withValue v (cutVolume e v)) Q = 0 ∧
    eval (withValue v (upperVolume e v)) Q = 0

/-- A witness to the nonvanishing of the descent polynomial. -/
theorem descent_nonzero (e : ℝ) :
    ∃ (n : ℕ) (Q : Raw), Q ≠ 0 ∧ ∀ (v : Input) (a t : ℝ), fits v a t →
    eval v Q = eval v W ^ 4 *
    ((eval v W ^ n * eval (point a t (v 6)) (certificate e)) *
     (eval v W ^ n * eval (point (-a) t (v 6)) (certificate e)) *
     (eval v W ^ n * eval (point a (-t) (v 6)) (certificate e)) *
     (eval v W ^ n * eval (point (-a) (-t) (v 6)) (certificate e))) := by
  obtain ⟨n,Q,hQ⟩ := descent (certificate e)
  refine ⟨n,Q,?_,hQ⟩
  obtain ⟨z,hp,hm⟩ := test_value e
  have v0 : sample z 0 = 1 := rfl
  have v1 : sample z 1 = 0 := rfl
  have v2 : sample z 2 = 0 := rfl
  have v3 : sample z 3 = 0 := rfl
  have v4 : sample z 4 = 0 := rfl
  have v5 : sample z 5 = 0 := rfl
  have hw : eval (sample z) W = 1 := by norm_num [W, U, v0, v1, v2, v3, v4]
  have hv : fits (sample z) 1 0 := by
    unfold fits
    rw [hw]
    norm_num [U, B, v0, v1, v2, v5]
  have h := hQ (sample z) 1 0 hv
  intro he
  rw [he, map_zero, hw, show sample z 6 = z from rfl, neg_zero] at h
  simp only [one_pow, one_mul] at h
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hm) hp) hm) h.symm

theorem both_sides {e : ℝ} (he : 0 < e) (he1 : e < 1) : AlgebraicCuts e := by
  obtain ⟨n,Q,hne,hQ⟩ := descent_nonzero e
  refine ⟨Q,hne,?_⟩
  intro v hw
  have ha : 0 ≤ normalA v := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hh (z : ℝ) : fits (withValue v z) (normalA v) (offset v) := by
    obtain ⟨hw', ha', ht'⟩ := same_coefficients v z
    rw [← ha', ← ht']
    exact normalized_fits _ (hw'.symm ▸ hw)
  constructor
  · have h₀ := certificate_vanishes e (normalA v) (offset v) (cutVolume e v)
      (fun h => volume_reduction he he1 v hw (lt_of_le_of_ne ha (Ne.symm h)))
    rw [hQ _ _ _ (hh _), show withValue v (cutVolume e v) 6 = cutVolume e v from rfl, h₀]
    simp
  · have h₀ := certificate_vanishes e (normalA v) (-offset v) (upperVolume e v)
      (fun h => upper_reduction he he1 v hw (lt_of_le_of_ne ha (Ne.symm h)))
    rw [hQ _ _ _ (hh _), show withValue v (upperVolume e v) 6 = upperVolume e v from rfl, h₀]
    simp

lemma normal_nonzero (v : Input) :
    0 < eval v W ↔ v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 ∨ v 4 ≠ 0 := by
  simp only [W, U, map_add, map_pow, eval_X]
  constructor
  · intro h
    by_contra! h'
    simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2] at h
  · rintro (h|h|h|h|h) <;> positivity

#print axioms both_sides
end Arnold1987
