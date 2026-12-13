import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Arnold 1987–14 — the two cap integrals
Lean 4.24.0 and mathlib v4.24.0.

This file starts at formula (1) of the note. It treats two real interval integrals
and the polynomial relation they imply. The five-dimensional measure identity
leading to (1) is proved in TubeVolume.lean.
-/
noncomputable section
namespace Arnold1987

open MeasureTheory MvPolynomial

/-- The clamped lower endpoint for one of the two caps, with u = a or -a. -/
def lower (e u t : ℝ) : ℝ := min e (max (-e) (-(t+u)))

def density (e u t s : ℝ) : ℝ :=
  (e^2-s^2) * (1+u*s) * (t+u+s)

def cap (e u t : ℝ) : ℝ := ∫ s in lower e u t..e, density e u t s

/-- Reduced expression from the two cap integrals, intended for a > 0. -/
def reduced (e a t : ℝ) : ℝ :=
  2 * Real.pi^2 / a * (cap e a t - cap e (-a) t)

/-- The primitive, written once for real values and for polynomial expressions.
The function c inserts constant real coefficients. -/
def prim {R : Type} [CommRing R] (c : ℝ → R) (e u t s : R) : R :=
  e^2*(t+u)*s + (e^2*(1+u*(t+u))*c (1/2))*s^2
  + ((e^2*u-(t+u))*c (1/3))*s^3
  - ((1+u*(t+u))*c (1/4))*s^4 - (u*c (1/5))*s^5

theorem primitive_deriv (e u t s : ℝ) :
    HasDerivAt (prim id e u t) (density e u t s) s := by
  have h := hasDerivAt_id' s
  have h₁ := h.const_mul (e^2*(t+u))
  have h₂ := (h.fun_pow 2).const_mul (e^2*(1+u*(t+u))*(1/2))
  have h₃ := (h.fun_pow 3).const_mul ((e^2*u-(t+u))*(1/3))
  have h₄ := (h.fun_pow 4).const_mul ((1+u*(t+u))*(1/4))
  have h₅ := (h.fun_pow 5).const_mul (u*(1/5))
  convert ((((h₁.fun_add h₂).fun_add h₃).fun_sub h₄).fun_sub h₅) using 1
  unfold density
  norm_num
  ring

theorem cap_exact (e u t : ℝ) :
    cap e u t = prim id e u t e - prim id e u t (lower e u t) := by
  have hc : Continuous (density e u t) := by unfold density; fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => primitive_deriv e u t s) (hc.intervalIntegrable _ _)

/-- Three possible lower endpoints. No order test occurs in the polynomial. -/
def endpoint {R : Type} [CommRing R] (i : Option Bool) (e u t : R) : R :=
  if i = none then -e else if i = some true then e else -(t+u)

theorem lower_choice (e u t : ℝ) :
    ∃ i : Option Bool, lower e u t = endpoint i e u t := by
  unfold lower
  rcases le_total e (max (-e) (-(t+u))) with h | h
  · exact ⟨some true, by rw [min_eq_left h]; rfl⟩
  · rw [min_eq_right h]
    rcases le_total (-e) (-(t+u)) with k | k
    · exact ⟨some false, by rw [max_eq_right k]; rfl⟩
    · exact ⟨none, by rw [max_eq_left k]; rfl⟩

abbrev ChoicePair := Option Bool × Option Bool
abbrev Poly := MvPolynomial (Fin 3) ℝ

def term {R : Type} [CommRing R] (c : ℝ → R) (i : Option Bool) (e u t : R) : R :=
  prim c e u t e - prim c e u t (endpoint i e u t)

theorem cap_choice (e u t : ℝ) :
    ∃ i : Option Bool, cap e u t = term id i e u t := by
  obtain ⟨i, hi⟩ := lower_choice e u t
  exact ⟨i, by rw [cap_exact, hi]; rfl⟩

/-- Coordinate order is a, t, Z. The tube radius is a real coefficient. -/
def point (a t z : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then a else if i = 1 then t else z

def rhs {R : Type} [CommRing R] (c : ℝ → R) (e : ℝ) (ij : ChoicePair)
    (a t : R) : R :=
  c (2 * Real.pi^2) * (term c ij.1 (c e) a t - term c ij.2 (c e) (-a) t)

def factor (e : ℝ) (ij : ChoicePair) : Poly :=
  X 0 * X 2 - rhs C e ij (X 0) (X 1)

def certificate (e : ℝ) : Poly := ∏ ij : ChoicePair, factor e ij

theorem eval_factor (e a t z : ℝ) (ij : ChoicePair) :
    eval (point a t z) (factor e ij) = a*z - rhs id e ij a t := by
  have aux (i : Option Bool) (x y w : Poly) :
      eval (point a t z) (endpoint i x y w) =
        endpoint i (eval (point a t z) x) (eval (point a t z) y) (eval (point a t z) w) := by
    unfold endpoint
    split_ifs <;> simp only [map_neg, map_add]
  have h0 : point a t z 0 = a := rfl
  have h1 : point a t z 1 = t := rfl
  have h2 : point a t z 2 = z := rfl
  simp only [factor, rhs, term, prim, map_mul, map_pow, map_add, map_sub, map_neg,
    aux, map_one, eval_C, eval_X, h0, h1, h2, id_eq]

/-- At a = 1, t = 0 a value one above the branch makes this factor equal to one. -/
theorem factor_ne_zero (e : ℝ) (ij : ChoicePair) : factor e ij ≠ 0 := by
  intro h
  have he := eval_factor e 1 0 (rhs id e ij 1 0 + 1) ij
  rw [h, map_zero] at he
  linarith

theorem certificate_ne_zero (e : ℝ) : certificate e ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun ij _ => factor_ne_zero e ij)

/-- At a = 0 any value of z is allowed. At a ≠ 0 it must equal the two-cap
expression. No regularity of z as a function of the parameters is assumed. -/
theorem certificate_vanishes (e a t z : ℝ) (hz : a ≠ 0 → z = reduced e a t) :
    eval (point a t z) (certificate e) = 0 := by
  rw [certificate, eval_prod]
  obtain ⟨i, hi⟩ := cap_choice e a t
  obtain ⟨j, hj⟩ := cap_choice e (-a) t
  apply Finset.prod_eq_zero (Finset.mem_univ (i, j))
  rw [eval_factor]
  change a*z - 2*Real.pi^2 * (term id i e a t - term id j e (-a) t) = 0
  rw [← hi, ← hj]
  by_cases ha : a = 0
  · simp [ha]
  · rw [hz ha, reduced]
    field_simp
    ring

/-- One polynomial works for all a ≥ 0, all t and any exceptional values at a = 0.
The conclusion is about normalized parameters and the reduced integral. -/
theorem normalized_relation (e : ℝ) :
    ∃ P : Poly, P ≠ 0 ∧ ∀ a t z : ℝ, 0 ≤ a →
      (0 < a → z = reduced e a t) → eval (point a t z) P = 0 := by
  refine ⟨certificate e, certificate_ne_zero e, ?_⟩
  intro a t z ha hz
  exact certificate_vanishes e a t z (fun h => hz (lt_of_le_of_ne ha (Ne.symm h)))

/-! ## Elimination of the normalization radicals
The seven variables in raw order are p₁, p₂, p₃, q₁, q₂, c, Z.
Write U = |p|², W = |p|² + |q|², B = c². Thus W a² = U and W t² = B.
-/

abbrev Raw := MvPolynomial (Fin 7) ℝ
abbrev Input := Fin 7 → ℝ

def U : Raw := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
def W : Raw := U + X 3 ^ 2 + X 4 ^ 2
def B : Raw := X 5 ^ 2

def fits (v : Input) (a t : ℝ) : Prop :=
  eval v W * a^2 = eval v U ∧ eval v W * t^2 = eval v B

/-- After multiplication by a power of W, every polynomial in normalized
parameters admits a four-term expression over the raw polynomials. -/
theorem four_terms (P : Poly) :
    ∃ (n : ℕ) (r s u b : Raw), ∀ (v : Input) (a t : ℝ), fits v a t →
    eval v W ^ n * eval (point a t (v 6)) P =
      eval v r + a*eval v s + t*eval v u + a*t*eval v b := by
  induction P using MvPolynomial.induction_on with
  | C k =>
    refine ⟨0, C k, 0, 0, 0, ?_⟩
    intros
    simp
  | add p q hp hq =>
    obtain ⟨n,r,s,u,b,h⟩ := hp
    obtain ⟨m,r',s',u',b',k⟩ := hq
    refine ⟨n+m, W^m*r + W^n*r', W^m*s + W^n*s',
      W^m*u + W^n*u', W^m*b + W^n*b', ?_⟩
    intro v a t hv
    rw [map_add, pow_add, mul_add, mul_assoc, mul_comm (eval v W ^ n) (eval v W ^ m),
      mul_assoc, mul_left_comm (eval v W ^ n) (eval v W ^ m), mul_left_comm (eval v W ^ m) (eval v W ^ n) (eval (point a t (v 6)) q), h v a t hv, k v a t hv]
    simp only [map_add, map_mul, map_pow]
    ring
  | mul_X p i hp =>
    obtain ⟨n,r,s,u,b,h⟩ := hp
    have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases3 with rfl | rfl | rfl
    · refine ⟨n+1, U*s, W*r, U*b, W*u, ?_⟩
      intro v a t hv
      rw [map_mul, eval_X, pow_succ', mul_assoc, ← mul_assoc (eval v W ^ n), h v a t hv]
      simp only [map_mul, ← hv.1, show point a t (v 6) 0 = a from rfl]
      ring
    · refine ⟨n+1, B*u, B*b, W*r, W*s, ?_⟩
      intro v a t hv
      rw [map_mul, eval_X, pow_succ', mul_assoc, ← mul_assoc (eval v W ^ n), h v a t hv]
      simp only [map_mul, ← hv.2, show point a t (v 6) 1 = t from rfl]
      ring
    · refine ⟨n, r*X 6, s*X 6, u*X 6, b*X 6, ?_⟩
      intro v a t hv
      rw [map_mul, eval_X, ← mul_assoc, h v a t hv]
      simp only [map_mul, eval_X, show point a t (v 6) 2 = v 6 from rfl]
      ring

/-- Norm over the two independent signs, with both denominators cleared. -/
def normPoly (r s u b : Raw) : Raw :=
  (W^2*r^2 + W*U*s^2 - W*B*u^2 - U*B*b^2)^2 -
  4*W*U*(W*r*s - B*u*b)^2

theorem norm_identity (v : Input) (a t : ℝ) (hv : fits v a t) (r s u b : Raw) :
    eval v (normPoly r s u b) = eval v W ^ 4 *
    ((eval v r + a*eval v s + t*eval v u + a*t*eval v b) *
     (eval v r + (-a)*eval v s + t*eval v u + (-a)*t*eval v b) *
     (eval v r + a*eval v s + (-t)*eval v u + a*(-t)*eval v b) *
     (eval v r + (-a)*eval v s + (-t)*eval v u + (-a)*(-t)*eval v b)) := by
  simp only [normPoly, map_mul, map_add, map_sub, map_pow, map_ofNat, ← hv.1, ← hv.2]
  ring

/-- Descent gives an identity on all four sign choices, even when some coincide. -/
theorem descent (P : Poly) :
    ∃ (n : ℕ) (Q : Raw), ∀ (v : Input) (a t : ℝ), fits v a t →
    eval v Q = eval v W ^ 4 *
    ((eval v W ^ n * eval (point a t (v 6)) P) *
     (eval v W ^ n * eval (point (-a) t (v 6)) P) *
     (eval v W ^ n * eval (point a (-t) (v 6)) P) *
     (eval v W ^ n * eval (point (-a) (-t) (v 6)) P)) := by
  obtain ⟨n,r,s,u,b,h⟩ := four_terms P
  refine ⟨n, normPoly r s u b, ?_⟩
  intro v a t hv
  have ha : fits v (-a) t := by simpa only [fits, neg_sq] using hv
  have ht : fits v a (-t) := by simpa only [fits, neg_sq] using hv
  have hat : fits v (-a) (-t) := by simpa only [fits, neg_sq] using hv
  rw [h v a t hv, h v (-a) t ha, h v a (-t) ht, h v (-a) (-t) hat]
  exact norm_identity v a t hv r s u b

/-- At p = (1,0,0), q = 0, c = 0, only finitely many candidate roots occur.
Pick a single value off both lists to certify nonvanishing after descent. -/
theorem test_value (e : ℝ) :
    ∃ z : ℝ, eval (point 1 0 z) (certificate e) ≠ 0 ∧
      eval (point (-1) 0 z) (certificate e) ≠ 0 := by
  obtain ⟨z,hz⟩ := ((Set.finite_range (fun ij => rhs id e ij 1 0)).union
    (Set.finite_range (fun ij => -rhs id e ij (-1) 0))).exists_notMem
  refine ⟨z, ?_, ?_⟩
  · rw [certificate, eval_prod, Finset.prod_ne_zero_iff]
    intro ij _ h
    rw [eval_factor] at h
    exact hz (Or.inl ⟨ij, by linarith⟩)
  · rw [certificate, eval_prod, Finset.prod_ne_zero_iff]
    intro ij _ h
    rw [eval_factor] at h
    exact hz (Or.inr ⟨ij, by linarith⟩)

def sample (z : ℝ) (i : Fin 7) : ℝ :=
  if i = 0 then 1 else if i = 6 then z else 0

/-- One nonzero polynomial in the seven raw variables works for all compatible
normalized parameters. It is not required to remain nonzero in every fiber. -/
theorem raw_relation (e : ℝ) :
    ∃ Q : Raw, Q ≠ 0 ∧ ∀ (v : Input) (a t : ℝ), fits v a t → 0 ≤ a →
      (0 < a → v 6 = reduced e a t) → eval v Q = 0 := by
  obtain ⟨n,Q,hQ⟩ := descent (certificate e)
  refine ⟨Q, ?_, ?_⟩
  · obtain ⟨z,hp,hm⟩ := test_value e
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
  · intro v a t hv ha hz
    have h0 := certificate_vanishes e a t (v 6)
      (fun h => hz (lt_of_le_of_ne ha (Ne.symm h)))
    rw [hQ v a t hv, h0]
    simp

def normalA (v : Input) := Real.sqrt (eval v U) / Real.sqrt (eval v W)
def offset (v : Input) := v 5 / Real.sqrt (eval v W)

theorem normalized_fits (v : Input) (hw : 0 < eval v W) :
    fits v (normalA v) (offset v) := by
  have hu : 0 ≤ eval v U := by
    simp only [U, map_add, map_pow, eval_X]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  unfold fits normalA offset
  rw [div_pow, div_pow, Real.sq_sqrt hu, Real.sq_sqrt hw.le]
  simp only [B, map_pow, eval_X]
  constructor <;> field_simp

/-- The algebraic conclusion for the two-cap expression in the original five
normal coefficients, the hyperplane offset and the putative volume.
TubeVolume.lean proves the geometric equality used here. -/
theorem cap_polynomial (e : ℝ) :
    ∃ Q : Raw, Q ≠ 0 ∧ ∀ v : Input, 0 < eval v W →
      (0 < normalA v → v 6 = reduced e (normalA v) (offset v)) → eval v Q = 0 := by
  obtain ⟨Q,hQ,h⟩ := raw_relation e
  refine ⟨Q,hQ,?_⟩
  intro v hw
  exact h v _ _ (normalized_fits v hw) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Replace only the seventh coordinate, the volume variable. -/
def withValue (v : Input) (z : ℝ) (i : Fin 7) : ℝ :=
  if i = 6 then z else v i

theorem same_coefficients (v : Input) (z : ℝ) :
    eval (withValue v z) W = eval v W ∧
    normalA (withValue v z) = normalA v ∧ offset (withValue v z) = offset v := by
  have v0 : withValue v z 0 = v 0 := rfl
  have v1 : withValue v z 1 = v 1 := rfl
  have v2 : withValue v z 2 = v 2 := rfl
  have v3 : withValue v z 3 = v 3 := rfl
  have v4 : withValue v z 4 = v 4 := rfl
  have v5 : withValue v z 5 = v 5 := rfl
  simp only [normalA, offset, U, W, map_add, map_pow, eval_X, v0, v1, v2, v3, v4, v5, and_self]

/-- An unconditional polynomial identity for the integral expression.
Any assignment of values at a = 0 is allowed, and the same Q works for all of them. -/
theorem reduced_is_algebraic (e : ℝ) :
    ∃ Q : Raw, Q ≠ 0 ∧ ∀ (v : Input) (exceptional : ℝ), 0 < eval v W →
      eval (withValue v (if 0 < normalA v then reduced e (normalA v) (offset v)
                          else exceptional)) Q = 0 := by
  obtain ⟨Q,hQ,h⟩ := cap_polynomial e
  refine ⟨Q,hQ,?_⟩
  intro v exceptional hw
  let z := if 0 < normalA v then reduced e (normalA v) (offset v) else exceptional
  obtain ⟨hW,hA,ht⟩ := same_coefficients v z
  apply h (withValue v z) (hW.symm ▸ hw)
  rw [hA, ht]
  intro ha
  change z = _
  exact if_pos ha

/-- A separate identity used before (1). The length of a clipped interval
in a latitude variable is the difference of two positive parts. -/
theorem clipped_length (r d : ℝ) (hr : 0 ≤ r) :
    max 0 (min r d + r) = max (d+r) 0 - max (d-r) 0 := by
  rcases le_total d (-r) with h | h
  · rw [min_eq_right (by linarith : d ≤ r), max_eq_left (by linarith : d+r ≤ 0),
        max_eq_right (by linarith : d+r ≤ 0), max_eq_right (by linarith : d-r ≤ 0)]
    ring
  rcases le_total d r with k | k
  · rw [min_eq_right k, max_eq_right (by linarith : 0 ≤ d+r),
        max_eq_left (by linarith : 0 ≤ d+r), max_eq_right (by linarith : d-r ≤ 0)]
    ring
  · rw [min_eq_left k, max_eq_right (by linarith : 0 ≤ r+r),
        max_eq_left (by linarith : 0 ≤ d+r), max_eq_left (by linarith : 0 ≤ d-r)]
    ring

#print axioms clipped_length
#print axioms cap_exact
#print axioms normalized_relation
#print axioms cap_polynomial
#print axioms reduced_is_algebraic
end Arnold1987
