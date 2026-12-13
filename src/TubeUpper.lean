import TubeIdentities
import TubeUniversalDegree

/-! Upper degree bounds from the four nontrivial chambers. A sole middle cap
and a full cap minus a middle cap each contribute four. The remaining two
terms each have a sign symmetry, so each contributes only two. -/
noncomputable section
namespace Arnold1987.AllDims
open MeasureTheory MvPolynomial
variable {h d : ℕ} {e : ℝ}

private lemma deg_mul {P Q : RawHD h d} {r s : ℕ} (hr : degreeOf (.inl 2) P ≤ r)
    (hs : degreeOf (.inl 2) Q ≤ s) : degreeOf (.inl 2) (P*Q) ≤ r+s :=
  (degreeOf_mul_le _ _ _).trans (Nat.add_le_add hr hs)

private lemma inside_cases (P : Caps h d e) (_he : 0 < e) {a t : ℝ} (_ha : 0 < a)
    (hl : -(e+a) < t) (hu : t < e+a) :
    value P.M P.T e a t = P.M a t ∨
    value P.M P.T e a t = P.T a t - P.M (-a) t ∨
    value P.M P.T e a t = P.T a t ∨
    value P.M P.T e a t = P.M a t - P.M (-a) t := by
  unfold value part
  rw [if_neg (show ¬ t+a ≤ -e by linarith), if_neg (show ¬ e ≤ t + -a by linarith)]
  split_ifs <;> simp

theorem upper_inside {h d : ℕ} {e : ℝ} (P : Caps h d e) (he : 0 < e)
    (hT : ∀ a t, P.T (-a) (-t) = -P.T a t) :
    ∃ Q : RawHD h d, Q ≠ 0 ∧ degreeOf (.inl 2) Q ≤ 12 ∧
      ∀ (v : InputHD h d) (a t : ℝ), Fits v a t →
      (0 < a ∧ -(e+a) < t ∧ t < e+a ∧ a^(2*h+1)*v (.inl 2) = value P.M P.T e a t ∨ a=0) →
      eval v Q = 0 := by
  obtain ⟨M,hM⟩ := P.mp
  obtain ⟨R,hR⟩ := P.tp.sub P.mp.fa
  obtain ⟨T,ht⟩ := P.tp
  obtain ⟨S,hS⟩ := P.mp.sub P.mp.fa
  have ho : Odd (2*h+1) := ⟨h,rfl⟩
  obtain ⟨A,hA,hA',ka⟩ := quartic h d _ ho M
  obtain ⟨B,hB,hB',kb⟩ := quartic h d _ ho R
  obtain ⟨U,hU,hU',ku⟩ := quad h d _ ho T true (by
    intro a t
    rw [← ht,← ht]
    exact hT a t)
  obtain ⟨V,hV,hV',kv⟩ := quad h d _ ho S false (by
    intro a t
    rw [← hS,← hS]
    simp)
  refine ⟨(A*B)*(U*V),mul_ne_zero (mul_ne_zero hA hB) (mul_ne_zero hU hV),
    deg_mul (deg_mul hA' hB') (deg_mul hU' hV'),?_⟩
  intro v a t hv hz
  simp only [map_mul,mul_eq_zero]
  rcases hz with ⟨ha,hl,hr,heq⟩|h0
  · rcases inside_cases P he ha hl hr with h|h|h|h
    · exact Or.inl (Or.inl (ka v a t hv (fun _ => heq.trans (h.trans (hM a t)))))
    · exact Or.inl (Or.inr (kb v a t hv (fun _ => heq.trans (h.trans (hR a t)))))
    · exact Or.inr (Or.inl (ku v a t hv (fun _ => heq.trans (h.trans (ht a t)))))
    · exact Or.inr (Or.inr (kv v a t hv (fun _ => heq.trans (h.trans (hS a t)))))
  · exact Or.inl (Or.inl (ka v a t hv (fun hn => (hn h0).elim)))

theorem upper_all {h d : ℕ} {e : ℝ} (P : Caps h d e) (he : 0 < e)
    (hT : ∀ a t, P.T (-a) (-t) = -P.T a t)
    (hC : ∀ a t, P.T a t - P.T (-a) t = mass h d e a) :
    ∃ Q : RawHD h d, Q ≠ 0 ∧ degreeOf (.inl 2) Q ≤ 14 ∧
      ∀ (v : InputHD h d) (a t : ℝ), Fits v a t →
      (0 < a ∧ a^(2*h+1)*v (.inl 2) = value P.M P.T e a t ∨ a=0) →
      eval v Q = 0 := by
  obtain ⟨Q,hQ,hQ',k⟩ := upper_inside P he hT
  let V := volume.real (tubeAll h d e)
  let Z : RawHD h d := X (.inl 2)
  have hz : degreeOf (.inl 2) Z ≤ 1 := by simp [Z,degreeOf_X]
  have hw : degreeOf (.inl 2) (Z-C V) ≤ 1 :=
    (degreeOf_sub_le _ _ _).trans (max_le hz (by simp [degreeOf_C]))
  have hne : Z-C V ≠ 0 := by
    intro h
    have hh := congrArg (eval (fun _ => V+1)) h
    rw [map_sub,eval_C,map_zero] at hh
    unfold Z at hh
    rw [eval_X] at hh
    linarith
  refine ⟨Q*Z*(Z-C V),mul_ne_zero (mul_ne_zero hQ (X_ne_zero _)) hne,
    deg_mul (deg_mul hQ' hz) hw,?_⟩
  intro v a t hv hy
  simp only [Z,map_mul,map_sub,eval_C,eval_X,mul_eq_zero]
  rcases hy with ⟨ha,heq⟩|h0
  · rcases le_or_gt t (-(e+a)) with hl|hl
    · have h : value P.M P.T e a t = 0 := by
        unfold value part
        rw [if_pos (show t+a ≤ -e by linarith), if_pos (show t + -a ≤ -e by linarith),sub_zero]
      exact Or.inl (Or.inr ((mul_eq_zero.mp (heq.trans h)).resolve_left (by positivity)))
    rcases lt_or_ge t (e+a) with hu|hu
    · exact Or.inl (Or.inl (k v a t hv (Or.inl ⟨ha,hl,hu,heq⟩)))
    · have heval : value P.M P.T e a t = mass h d e a := by
        unfold value part
        rw [if_neg (show ¬ t+a ≤ -e by linarith),if_pos (show e ≤ t+a by linarith),
          if_neg (show ¬ t + -a ≤ -e by linarith),if_pos (show e ≤ t + -a by linarith),hC]
      exact Or.inr (sub_eq_zero.mpr (mul_left_cancel₀ (by positivity : a^(2*h+1) ≠ 0)
        (heq.trans heval)))
  · exact Or.inl (Or.inl (k v a t hv (Or.inr h0)))

#print axioms upper_inside
#print axioms upper_all
end Arnold1987.AllDims


