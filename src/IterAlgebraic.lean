import IterBase
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.Reverse

noncomputable section
namespace Arnold1987.Iter
open Polynomial
variable {ι : Type}

private abbrev R (ι : Type) := MvPolynomial ι ℝ
private abbrev A (ι : Type) := (ι → ℝ) → ℝ

/-- Polynomial coefficients act on the ring of actual functions by pointwise
evaluation. This function ring is allowed to contain zero divisors. -/
private def ev : R ι →+* A ι where
  toFun P x := MvPolynomial.eval x P
  map_zero' := by funext x; exact map_zero (MvPolynomial.eval x)
  map_one' := by funext x; exact map_one (MvPolynomial.eval x)
  map_add' P Q := by funext x; exact map_add (MvPolynomial.eval x) P Q
  map_mul' P Q := by funext x; exact map_mul (MvPolynomial.eval x) P Q

local instance : Algebra (R ι) (A ι) := ev.toAlgebra

private lemma aeval_at (P : Polynomial (R ι)) (f : A ι) (x : ι → ℝ) :
    aeval f P x = eval₂ (MvPolynomial.eval x) (f x) P := by
  rw [aeval_def]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, Pi.add_apply, hp, hq, eval₂_add]
  | monomial n c => rw [eval₂_monomial, Pi.mul_apply, Pi.pow_apply, eval₂_monomial]; rfl

private lemma pointwise {f : A ι} : IsAlgebraic (R ι) f ↔
    ∃ P : Polynomial (R ι), P ≠ 0 ∧ ∀ x, eval₂ (MvPolynomial.eval x) (f x) P = 0 := by
  constructor
  · rintro ⟨P,hP,h⟩
    exact ⟨P,hP, fun x => (aeval_at P f x).symm.trans (congrFun h x)⟩
  · rintro ⟨P,hP,h⟩
    exact ⟨P,hP, funext fun x => (aeval_at P f x).trans (h x)⟩

private lemma piecewise {f g k : A ι} (hf : IsAlgebraic (R ι) f)
    (hg : IsAlgebraic (R ι) g) (hk : ∀ x, k x = f x ∨ k x = g x) :
    IsAlgebraic (R ι) k := by
  obtain ⟨P,hP,h⟩ := pointwise.mp hf
  obtain ⟨Q,hQ,h'⟩ := pointwise.mp hg
  refine pointwise.mpr ⟨P*Q,mul_ne_zero hP hQ,?_⟩
  intro x
  rw [eval₂_mul]
  rcases hk x with hx|hx
  · rw [hx,h,zero_mul]
  · rw [hx,h',mul_zero]

/-- Multiplication by X covers the totalized inverse at zero. -/
private lemma reciprocal {f : A ι} (hf : IsAlgebraic (R ι) f) :
    IsAlgebraic (R ι) (fun x => (f x)⁻¹) := by
  obtain ⟨P,hP,h⟩ := pointwise.mp hf
  refine pointwise.mpr ⟨X*P.reverse, mul_ne_zero X_ne_zero (by simpa using hP),?_⟩
  intro x
  rw [eval₂_mul,eval₂_X]
  by_cases hx : f x = 0
  · rw [hx,inv_zero,zero_mul]
  letI := invertibleOfNonzero hx
  apply mul_eq_zero_of_right
  rw [← invOf_eq_inv]
  exact (eval₂_reverse_eq_zero_iff _ _ _).mpr (h x)

private lemma radical {f : A ι} (hf : IsAlgebraic (R ι) f) :
    IsAlgebraic (R ι) (fun x => Real.sqrt (f x)) := by
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  apply piecewise hf (isAlgebraic_zero (R := R ι) (A := A ι))
  intro x
  rw [Pi.pow_apply]
  rcases le_total 0 (f x) with h|h
  · exact Or.inl (Real.sq_sqrt h)
  · exact Or.inr (by simp [Real.sqrt_eq_zero_of_nonpos h])

private lemma built_pointwise {f : A ι} (hf : Built coords f) : IsAlgebraic (R ι) f := by
  induction hf with
  | atom h =>
    obtain ⟨i,rfl⟩ := h
    have H : (fun x : ι → ℝ => x i) = algebraMap (R ι) (A ι) (MvPolynomial.X i) := by
      funext x
      exact (MvPolynomial.eval_X (f := x) i).symm
    rw [H]
    exact isAlgebraic_algebraMap _
  | const c =>
    have H : (fun _ : ι → ℝ => c) = algebraMap (R ι) (A ι) (MvPolynomial.C c) := by
      funext x
      exact (MvPolynomial.eval_C (f := x) c).symm
    rw [H]
    exact isAlgebraic_algebraMap _
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | inv _ h => exact reciprocal h
  | sqrt _ h => exact radical h
  | cond _ _ _ _ h k =>
    apply piecewise h k
    intro x
    split_ifs <;> simp

/-- A single nonzero polynomial in all input coordinates and the value
annihilates a function built using arithmetic, square roots and comparisons.
No point of the domain is removed. -/
theorem Built.algebraic {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ} (hf : Built coords f) :
    ∃ P : MvPolynomial (Option ι) ℝ, P ≠ 0 ∧
     ∀ x : ι → ℝ, MvPolynomial.eval (fun i => i.elim (f x) x) P = 0 := by
  obtain ⟨P,hP,h⟩ := pointwise.mp (built_pointwise hf)
  refine ⟨(MvPolynomial.optionEquivLeft ℝ ι).symm P, ?_, ?_⟩
  · exact EmbeddingLike.map_ne_zero_iff.mpr hP
  intro x
  rw [MvPolynomial.optionEquivLeft_elim_eval,AlgEquiv.apply_symm_apply,eval_map]
  exact h x

#print axioms Built.algebraic

end Arnold1987.Iter
