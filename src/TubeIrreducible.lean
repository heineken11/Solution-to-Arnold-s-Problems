import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.BigOperators.Fin
noncomputable section
namespace Arnold1987.Boundary
section Univariate
open Polynomial

/-- Over any integral domain the only possible factors of this monic even
quartic force a square, either in the quadratic discriminant or the constant. -/
theorem irreducible_even_quartic {R : Type*} [CommRing R] [IsDomain R]
    (a b : R) (hb : ∀ t : R, t^2 ≠ b) (hc : ∀ t : R, t^2 ≠ a^2-b) :
    Irreducible ((X^2 + C a)^2 - C b) := by
  let Q : R[X] := (X^2 + C a)^2 - C b
  have hh : (C b).natDegree < ((X^2+C a)^2).natDegree := by
    rw [natDegree_C, natDegree_pow, natDegree_X_pow_add_C]
    decide
  have hm : Q.Monic :=
    ((monic_X_pow_add_C a (by decide : (2:ℕ) ≠ 0)).pow 2).sub_of_left (degree_lt_degree hh)
  have hd : Q.natDegree = 4 := by
    unfold Q
    rw [natDegree_sub_eq_left_of_natDegree_lt hh, natDegree_pow, natDegree_X_pow_add_C]
  rw [hm.irreducible_iff_natDegree']
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, natDegree_one] at hd
    contradiction
  intro f g hf hg hfg hgd
  rw [Finset.mem_Ioc,hd] at hgd
  have hfdeg := hf.natDegree_mul hg
  rw [hfg,hd] at hfdeg
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with h1|h2
  · apply hb ((-g.coeff 0)^2+a)
    rw [hg.eq_X_add_C h1] at hfg
    have E := congrArg (eval (-g.coeff 0)) hfg
    rw [eval_mul, eval_add, eval_X,eval_C, neg_add_cancel, mul_zero] at E
    simpa [Q, eval_sub, eval_pow, eval_add, sub_eq_zero] using E.symm
  have hf2 : f.natDegree = 2 := by omega
  have hf3 : f.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg3 : g.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hf2' : f.coeff 2 = 1 := by rw [←hf2, hf.coeff_natDegree]
  have hg2' : g.coeff 2 = 1 := by rw [←h2, hg.coeff_natDegree]
  have e0 := congrArg (fun p : R[X] => p.coeff 0) hfg
  have e1 := congrArg (fun p : R[X] => p.coeff 1) hfg
  have e2 := congrArg (fun p : R[X] => p.coeff 2) hfg
  have e3 := congrArg (fun p : R[X] => p.coeff 3) hfg
  norm_num [Q,sq,coeff_mul,Finset.Nat.antidiagonal_succ,coeff_add,coeff_sub,
    coeff_C,coeff_X,hf2',hg2',hf3,hg3] at e0 e1 e2 e3
  have hlin : f.coeff 1 + g.coeff 1 = 0 := by linear_combination e3
  have hcase : f.coeff 1 * (g.coeff 0 - f.coeff 0) = 0 := by
    linear_combination e1 - f.coeff 0 * hlin
  rcases mul_eq_zero.mp hcase with h|h
  · apply hb (a - f.coeff 0)
    linear_combination -e0 + f.coeff 0 * e2 - f.coeff 0 * g.coeff 1 * h
  · apply hc (f.coeff 0)
    linear_combination e0 - f.coeff 0 * h

end Univariate

open MvPolynomial

/-- A square polynomial has no regular zero. -/
private lemma not_square {ι : Type*} (P : MvPolynomial ι ℂ)
    (i : ι) (x : ι → ℂ) (hx : eval x P = 0)
    (hd : eval x (pderiv i P) ≠ 0) : ∀ Q, Q^2 ≠ P := by
  rintro Q rfl
  rw [map_pow] at hx
  have hh : eval x Q = 0 := by simpa using hx
  exact hd (by simp [hh])

/-- There are k+2 core coordinates and m+2 transverse coordinates.
The first transverse coordinate is indexed by none. -/
abbrev Idx (k m : ℕ) := Fin (k+2) ⊕ Fin (m+1)
abbrev Coeff (k m : ℕ) := MvPolynomial (Idx k m) ℂ

private def B (k m : ℕ) : Coeff k m := ∑ i : Fin (k+2), X (.inl i)^2
private def T (k m : ℕ) : Coeff k m := ∑ i : Fin (m+1), X (.inr i)^2
private def A (k m : ℕ) (e : ℂ) : Coeff k m := B k m + T k m + 1 - C e^2

private lemma B_not_square (k m : ℕ) : ∀ t : Coeff k m, t^2 ≠ C (4:ℂ) * B k m := by
  let v : Idx k m → ℂ := Sum.elim (Fin.cons 1 (Fin.cons Complex.I (fun _ => 0))) (fun _ => 0)
  apply not_square _ (.inl 0) v
  · simp [v, B, Fin.sum_univ_succ, Complex.I_sq]
  · norm_num [B, pderiv_C_mul, pderiv_pow, pderiv_X, Pi.single_apply, Fin.sum_univ_succ, v]

private lemma const_not_square (k m : ℕ) {e : ℂ} (he : e ≠ 0) :
    ∀ t : Coeff k m, t^2 ≠ A k m e ^ 2 - C (4:ℂ) * B k m := by
  let w : Idx k m → ℂ := Sum.elim (Fin.cons 1 (fun _ => 0)) (Fin.cons e (fun _ => 0))
  apply not_square _ (.inr 0) w
  · simp [A,B,T,w, Fin.sum_univ_succ]
    ring
  · have hd : eval w (pderiv (.inr 0) (A k m e ^ 2 - C (4:ℂ) * B k m)) = 8*e := by
      simp [A,B,T,w,Fin.sum_univ_succ,pderiv_X]
      ring
    rw [hd]
    exact mul_ne_zero (by norm_num) he

/-- The tube boundary equation over ℂ, with k+2 core and m+2 transverse variables. -/
def quartic (k m : ℕ) (e : ℂ) : MvPolynomial (Option (Idx k m)) ℂ :=
  let b := ∑ i : Fin (k+2), X (some (.inl i)) ^ 2
  let t := ∑ i : Fin (m+1), X (some (.inr i)) ^ 2
  (X none ^ 2 + (b + t + 1 - C e ^ 2)) ^ 2 - C 4 * b

/-- This covers all two-block dimensions with at least two variables in each.
It holds for every nonzero complex tube radius. -/
theorem quartic_irreducible (k m : ℕ) {e : ℂ} (he : e ≠ 0) :
    Irreducible (quartic k m e) := by
  rw [← MulEquiv.irreducible_iff (optionEquivLeft ℂ _)]
  simpa only [quartic, A, B, T, map_sub, map_mul, map_add, map_one, map_sum, map_pow,
    optionEquivLeft_X_none, optionEquivLeft_X_some, optionEquivLeft_C]
    using irreducible_even_quartic (A k m e) (C (4:ℂ) * B k m)
      (B_not_square k m) (const_not_square k m he)

#print axioms quartic_irreducible

end Arnold1987.Boundary
