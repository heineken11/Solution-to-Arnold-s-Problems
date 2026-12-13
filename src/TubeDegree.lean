import Arnold1987
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Arnold1987.TubeDegree
open MvPolynomial

/-! Bounds on the degree in the seventh variable (the cut volume). -/

private abbrev deg (P : Raw) := degreeOf 6 P

private lemma mulD {P Q : Raw} {m n : ℕ} (h : deg P ≤ m) (k : deg Q ≤ n) :
    deg (P*Q) ≤ m+n :=
  (degreeOf_mul_le 6 P Q).trans (Nat.add_le_add h k)

private lemma addD {P Q : Raw} {m n : ℕ} (h : deg P ≤ m) (k : deg Q ≤ n) :
    deg (P+Q) ≤ max m n :=
  (degreeOf_add_le 6 P Q).trans (max_le_max h k)

private lemma subD {P Q : Raw} {m n : ℕ} (h : deg P ≤ m) (k : deg Q ≤ n) :
    deg (P-Q) ≤ max m n :=
  (degreeOf_sub_le 6 P Q).trans (max_le_max h k)

private lemma sqD {P : Raw} {m : ℕ} (h : deg P ≤ m) : deg (P^2) ≤ 2*m :=
  (degreeOf_pow_le 6 P 2).trans (Nat.mul_le_mul_left 2 h)

private lemma xD {i : Fin 7} (h : 6 ≠ i) : deg (X i) ≤ 0 := by
  simp [deg, degreeOf_X, h]

private lemma zD : deg (X 6) ≤ 1 := by simp [deg, degreeOf_X]
private lemma uD : deg U ≤ 0 :=
  addD (addD (sqD (xD (by decide))) (sqD (xD (by decide)))) (sqD (xD (by decide)))
private lemma wD : deg W ≤ 0 :=
  addD (addD uD (sqD (xD (by decide)))) (sqD (xD (by decide)))
private lemma bD : deg B ≤ 0 := sqD (xD (by decide))
private lemma pwD (n : ℕ) : deg (W^n) ≤ 0 :=
  (degreeOf_pow_le 6 W n).trans (by simpa using Nat.mul_le_mul_left n wD)

private lemma normD {r s u b : Raw} (hr : deg r ≤ 0) (hs : deg s ≤ 1)
    (hu : deg u ≤ 0) (hb : deg b ≤ 0) : deg (normPoly r s u b) ≤ 4 := by
  have four : deg 4 ≤ 0 := by
    rw [show (4 : Raw) = C 4 by rw [map_ofNat], deg, degreeOf_C]
  exact subD (sqD (subD (subD
      (addD (mulD (sqD wD) (sqD hr)) (mulD (mulD wD uD) (sqD hs)))
      (mulD (mulD wD bD) (sqD hu))) (mulD (mulD uD bD) (sqD hb))))
    (mulD (mulD (mulD four wD) uD)
      (sqD (subD (mulD (mulD wD hr) hs) (mulD (mulD bD hu) hb))))

private lemma freeze (Q : Raw) :
    ∃ P : Raw, deg P ≤ 0 ∧ ∀ v : Input, eval v P = eval (withValue v 0) Q := by
  induction Q using MvPolynomial.induction_on with
  | C k => exact ⟨C k, by simp [deg, degreeOf_C], by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp', ep⟩ := hp
    obtain ⟨q', hq', eq⟩ := hq
    exact ⟨p'+q', addD hp' hq', by simp only [map_add, ep, eq, forall_const]⟩
  | mul_X p i hp =>
    obtain ⟨p', hp', ep⟩ := hp
    by_cases hi : i = 6
    · exact ⟨0, by simp [deg], by simp [withValue, hi]⟩
    · exact ⟨p'*X i, mulD hp' (xD (Ne.symm hi)), by simp [ep, withValue, hi]⟩

private theorem coeffs (e : ℝ) (ij : ChoicePair) :
    ∃ (n : ℕ) (r s u b : Raw), deg r ≤ 0 ∧ deg s ≤ 1 ∧ deg u ≤ 0 ∧ deg b ≤ 0 ∧
    ∀ (v : Input) (a t : ℝ), fits v a t →
    eval v W ^ n * (a*v 6 - rhs id e ij a t) =
      eval v r + a*eval v s + t*eval v u + a*t*eval v b := by
  obtain ⟨n,r,s,u,b,h⟩ := four_terms (factor e ij)
  obtain ⟨r',hr,er⟩ := freeze r
  obtain ⟨s',hs,es⟩ := freeze s
  obtain ⟨u',hu,eu⟩ := freeze u
  obtain ⟨b',hb,eb⟩ := freeze b
  refine ⟨n,r',s'+W^n*X 6,u',b',hr,addD hs (mulD (pwD n) zD),hu,hb,?_⟩
  intro v a t hv
  have hv0 : fits (withValue v 0) a t := by
    simpa [fits, U, W, B, withValue] using hv
  have H := h (withValue v 0) a t hv0
  rw [eval_factor, (same_coefficients v 0).1, show withValue v 0 6 = 0 by rfl] at H
  rw [er, map_add, es, map_mul, map_pow, eval_X, eu, eb]
  linear_combination H

private lemma test (e : ℝ) (ij : ChoicePair) : ∃ v : Input, fits v 1 0 ∧
    eval v W = 1 ∧ 1 * v 6 - rhs id e ij 1 0 ≠ 0 ∧
      (-1) * v 6 - rhs id e ij (-1) 0 ≠ 0 := by
  obtain ⟨z,hp,hm⟩ := test_value e
  have hw : eval (sample z) W = 1 := by simp +decide [sample, W, U]
  have hv : fits (sample z) 1 0 := by
    unfold fits
    rw [hw]
    simp +decide [sample, U, B]
  rw [certificate, eval_prod, Finset.prod_ne_zero_iff] at hp hm
  specialize hp ij (Finset.mem_univ _)
  specialize hm ij (Finset.mem_univ _)
  rw [eval_factor] at hp hm
  exact ⟨sample z,hv,hw,hp,hm⟩

private def kills (e : ℝ) (ij : ChoicePair) (Q : Raw) : Prop :=
  ∀ (v : Input) (a t : ℝ), fits v a t → 0 < a →
    a * v 6 = rhs id e ij a t → eval v Q = 0

private lemma quartic (e : ℝ) (ij : ChoicePair) :
    ∃ Q : Raw, Q ≠ 0 ∧ deg Q ≤ 4 ∧ kills e ij Q := by
  obtain ⟨n,r,s,u,b,hr,hs,hu,hb,h⟩ := coeffs e ij
  refine ⟨normPoly r s u b, ?_, normD hr hs hu hb, ?_⟩
  · obtain ⟨v,hv,hw,hp,hm⟩ := test e ij
    have hv' : fits v (-1) 0 := by simpa only [fits, neg_sq] using hv
    have H := norm_identity v 1 0 hv r s u b
    rw [neg_zero, ← h v 1 0 hv, ← h v (-1) 0 hv', hw] at H
    intro he
    rw [he, map_zero] at H
    simp only [one_pow, one_mul] at H hp
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hm) hp) hm) H.symm
  · intro v a t hv _ hz
    rw [norm_identity v a t hv, ← h v a t hv, hz, sub_self]
    simp

private lemma quad (e : ℝ) (ij : ChoicePair) (kind : Bool)
    (odd : ∀ a t : ℝ, rhs id e ij (-a) (if kind then -t else t) = -rhs id e ij a t) :
    ∃ Q : Raw, Q ≠ 0 ∧ deg Q ≤ 2 ∧ kills e ij Q := by
  obtain ⟨n,r,s,u,b,hr,hs,hu,hb,h⟩ := coeffs e ij
  have nonzero : ∃ v, eval v U = 1 ∧ eval v W = 1 ∧ eval v B = 0 ∧ eval v s ≠ 0 := by
    obtain ⟨v,hv,hw,hp,hm⟩ := test e ij
    have hv' : fits v (-1) 0 := by simpa only [fits, neg_sq] using hv
    have H := h v 1 0 hv
    have H' := h v (-1) 0 hv'
    have hodd := odd 1 0
    simp only [neg_zero, ite_self] at hodd
    rw [hodd, hw] at H'
    rw [hw] at H
    refine ⟨v, by rw [← hv.1, hw]; norm_num, hw, by rw [← hv.2]; ring, ?_⟩
    intro hz
    apply hp
    simp only [one_pow] at H H'
    linarith
  obtain ⟨v,hU,hW,hB,hN⟩ := nonzero
  cases kind
  · refine ⟨W*s^2 - B*b^2, ?_, subD (mulD wD (sqD hs)) (mulD bD (sqD hb)), ?_⟩
    · intro he
      have hh := congrArg (eval v) he
      simp [hW,hB,hN] at hh
    · intro w a t hw ha hz
      have hw' : fits w (-a) t := by simpa only [fits, neg_sq] using hw
      have H := h w a t hw
      have H' := h w (-a) t hw'
      have hodd := odd a t
      simp only [Bool.false_eq_true, if_false] at hodd
      rw [hodd, ← hz] at H'
      rw [← hz] at H
      have hsb : eval w s = -t*eval w b := by
        apply mul_left_cancel₀ ha.ne'
        linear_combination H' / 2 - H / 2
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hw.2, hsb]
      ring
  · refine ⟨U*s^2 - B*u^2, ?_, subD (mulD uD (sqD hs)) (mulD bD (sqD hu)), ?_⟩
    · intro he
      have hh := congrArg (eval v) he
      simp [hU,hB,hN] at hh
    · intro w a t hw _ hz
      have hw' : fits w (-a) (-t) := by simpa only [fits, neg_sq] using hw
      have H := h w a t hw
      have H' := h w (-a) (-t) hw'
      have hodd := odd a t
      simp only [if_true] at hodd
      rw [hodd, ← hz] at H'
      rw [← hz] at H
      have hsu : a*eval w s = -t*eval w u := by
        linear_combination H' / 2 - H / 2
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hw.1, ← hw.2]
      linear_combination eval w W * (a*eval w s - t*eval w u) * hsu

private def m : ChoicePair := (some false, some true)
private def d : ChoicePair := (none, some false)
private def s : ChoicePair := (some false, some false)
private def f : ChoicePair := (none, some true)

private lemma odd_s (e a t : ℝ) : rhs id e s (-a) t = -rhs id e s a t := by
  simp only [rhs, s, neg_neg]
  ring

private lemma odd_f (e a t : ℝ) : rhs id e f (-a) (-t) = -rhs id e f a t := by
  simp [rhs, f, term, endpoint, prim]
  ring

/-- Twice the volume of a central half, normalized as an actual volume. -/
def total (e : ℝ) := 16 * Real.pi^2 * (e^3 / 3 + e^5 / 15)

private lemma both_full (e a t : ℝ) : rhs id e (none,none) a t = a * total e := by
  simp [rhs, term, endpoint, prim, total]
  ring

private lemma cap0 (e a t : ℝ) (h : t+a ≤ -e) :
    cap e a t = term id (some true) e a t := by
  rw [cap_exact, lower, min_eq_left (by exact le_trans (by linarith : e ≤ - (t+a)) (le_max_right _ _))]
  rfl

private lemma cap1 (e a t : ℝ) (h : -e ≤ t+a) (k : t+a ≤ e) :
    cap e a t = term id (some false) e a t := by
  rw [cap_exact, lower, max_eq_right (by linarith : -e ≤ -(t+a)),
    min_eq_right (by linarith : -(t+a) ≤ e)]
  rfl

private lemma cap2 (e a t : ℝ) (h : e ≤ t+a) (he : 0 ≤ e) :
    cap e a t = term id none e a t := by
  rw [cap_exact, lower, max_eq_left (by linarith : -(t+a) ≤ -e),
    min_eq_right (by linarith : -e ≤ e)]
  rfl

private lemma branch {e a t z : ℝ} (ha : 0 < a) (hz : z = reduced e a t)
    {i j : Option Bool} (hi : cap e a t = term id i e a t)
    (hj : cap e (-a) t = term id j e (-a) t) :
    a*z = rhs id e (i,j) a t := by
  rw [hz, reduced, hi, hj]
  simp only [rhs, id_eq]
  field_simp

private lemma interior {e a t z : ℝ} (he : 0 < e) (ha : 0 < a)
    (ht : -(e+a) < t ∧ t < e+a) (hz : z = reduced e a t) :
    a*z = rhs id e m a t ∨ a*z = rhs id e s a t ∨
    a*z = rhs id e f a t ∨ a*z = rhs id e d a t := by
  rcases le_total (t+a) e with hp | hp
  · have h := cap1 e a t (by linarith [ht.1]) hp
    rcases le_total (t + -a) (-e) with hn | hn
    · exact Or.inl (branch ha hz h (cap0 _ _ _ hn))
    · exact Or.inr (Or.inl (branch ha hz h (cap1 _ _ _ hn (by linarith [ht.2]))))
  · have h := cap2 e a t hp he.le
    rcases le_total (t + -a) (-e) with hn | hn
    · exact Or.inr (Or.inr (Or.inl (branch ha hz h (cap0 _ _ _ hn))))
    · exact Or.inr (Or.inr (Or.inr (branch ha hz h (cap1 _ _ _ hn (by linarith [ht.2])))))

private lemma exterior {e a t z : ℝ} (he : 0 < e) (ha : 0 < a)
    (ht : ¬ (-(e+a) < t ∧ t < e+a)) (hz : z = reduced e a t) :
    z = 0 ∨ z = total e := by
  by_cases hn : t ≤ -(e+a)
  · left
    rw [hz, reduced, cap0 e a t (by linarith), cap0 e (-a) t (by linarith)]
    simp [term, endpoint]
  · have hp : e+a ≤ t := le_of_not_gt fun h => ht ⟨lt_of_not_ge hn,h⟩
    right
    apply mul_left_cancel₀ ha.ne'
    rw [← both_full e a t]
    exact branch ha hz (cap2 _ _ _ (by linarith) he.le) (cap2 _ _ _ (by linarith) he.le)

theorem inside_rel (e : ℝ) (he : 0 < e) :
    ∃ Q : Raw, Q ≠ 0 ∧ degreeOf 6 Q ≤ 12 ∧
    ∀ (v : Input) (a t : ℝ), fits v a t → 0 ≤ a →
      (0 < a → v 6 = reduced e a t) → (0 < a → -(e+a) < t ∧ t < e+a) → eval v Q = 0 := by
  obtain ⟨P,hP,p4,kp⟩ := quartic e m
  obtain ⟨R,hR,r4,kr⟩ := quartic e d
  obtain ⟨L,hL,l2,kl⟩ := quad e f true (odd_f e)
  obtain ⟨J,hJ,j2,kj⟩ := quad e s false (odd_s e)
  have hU : U ≠ 0 := by
    intro h
    have hh := congrArg (eval (sample 0)) h
    simp +decide [sample, U] at hh
  refine ⟨U*P*R*L*J, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hU hP) hR) hL) hJ,
    mulD (mulD (mulD (mulD uD p4) r4) l2) j2, ?_⟩
  intro v a t hv ha hz ht
  simp only [map_mul]
  rcases ha.eq_or_lt with h0 | h
  · rw [← hv.1, ← h0]
    ring
  · rcases interior he h (ht h) (hz h) with hp | hj | hl | hr
    · simp [kp v a t hv h hp]
    · simp [kj v a t hv h hj]
    · simp [kl v a t hv h hl]
    · simp [kr v a t hv h hr]

private lemma nonzero_linear (c : ℝ) : (X 6 - C c : Raw) ≠ 0 := by
  intro h
  have hh := congrArg (eval (sample (c+1))) h
  simp +decide [sample] at hh

theorem full_rel (e : ℝ) (he : 0 < e) :
    ∃ Q : Raw, Q ≠ 0 ∧ degreeOf 6 Q ≤ 14 ∧
    ∀ (v : Input) (a t : ℝ), fits v a t → 0 ≤ a →
      (0 < a → v 6 = reduced e a t) → eval v Q = 0 := by
  obtain ⟨P,hP,p12,kp⟩ := inside_rel e he
  refine ⟨P*(X 6-C 0)*(X 6-C (total e)), mul_ne_zero
      (mul_ne_zero hP (nonzero_linear _)) (nonzero_linear _),
    mulD (mulD p12 (subD zD (degreeOf_C (0:ℝ) (6:Fin 7)).le))
      (subD zD (degreeOf_C (total e) (6:Fin 7)).le), ?_⟩
  intro v a t hv ha hz
  simp only [map_mul, map_sub, eval_X, eval_C]
  rcases ha.eq_or_lt with h0 | h
  · simp [kp v a t hv ha hz (by rw [← h0]; simp)]
  · by_cases ht : -(e+a) < t ∧ t < e+a
    · simp [kp v a t hv ha hz (fun _ => ht)]
    · rcases exterior he h ht (hz h) with h1 | h2
      · simp [h1]
      · simp [h2]

/-- A raw polynomial of volume-degree at most twelve works for the open offset range.
The exceptional direction imposes no constraint on the assigned value. -/
theorem degree12 (e : ℝ) (he : 0 < e) :
    ∃ Q : Raw, Q ≠ 0 ∧ degreeOf 6 Q ≤ 12 ∧
    ∀ v : Input, 0 < eval v W →
      (0 < normalA v → v 6 = reduced e (normalA v) (offset v)) →
      (-(e + normalA v) < offset v ∧ offset v < e + normalA v) → eval v Q = 0 := by
  obtain ⟨Q,hQ,hdeg,h⟩ := inside_rel e he
  refine ⟨Q,hQ,hdeg,?_⟩
  intro v hw hz ht
  exact h v _ _ (normalized_fits v hw) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hz (fun _ => ht)

/-- A raw polynomial of volume-degree at most fourteen works for all offsets. -/
theorem degree14 (e : ℝ) (he : 0 < e) :
    ∃ Q : Raw, Q ≠ 0 ∧ degreeOf 6 Q ≤ 14 ∧
    ∀ v : Input, 0 < eval v W →
      (0 < normalA v → v 6 = reduced e (normalA v) (offset v)) → eval v Q = 0 := by
  obtain ⟨Q,hQ,hdeg,h⟩ := full_rel e he
  refine ⟨Q,hQ,hdeg,?_⟩
  intro v hw
  exact h v _ _ (normalized_fits v hw) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

#print axioms degree12
#print axioms degree14

open Set Filter
open scoped Topology

/-- Raw coordinate parameterized by orthogonal radii and a scale. -/
private def inp (v : Input) (θ n t z : ℝ) (i : Fin 7) :=
  if i = 6 then z else if i = 5 then n*t else
  if i.val < 3 then n * Real.cos θ * v i else n * Real.sin θ * v i

private def unitPair (v : Input) : Prop :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ v 3 ^ 2 + v 4 ^ 2 = 1

private lemma inorm {v : Input} (hv : unitPair v) {θ n : ℝ} (σ τ : ℝ) (hs : σ^2 = 1) (ht : τ^2 = 1) (ha : 0 < σ * Real.cos θ)
    (hn : 0 < τ * n) (t z : ℝ) :
    0 < eval (inp v θ n t z) W ∧ normalA (inp v θ n t z) = σ * Real.cos θ ∧
      offset (inp v θ n t z) = τ * t := by
  have hp : eval (inp v θ n t z) U = (n*Real.cos θ)^2 := by
    simp +decide [U, inp]
    linear_combination (n * Real.cos θ)^2 * hv.1
  have hq : eval (inp v θ n t z) W = n^2 := by
    rw [W, map_add, map_add, hp, map_pow, map_pow, eval_X, eval_X]
    change (n*Real.cos θ)^2 + (n*Real.sin θ*v 3)^2 + (n*Real.sin θ*v 4)^2 = n^2
    linear_combination (n * Real.sin θ)^2 * hv.2 + n^2 * Real.cos_sq_add_sin_sq θ
  have H : n^2 = (τ*n)^2 := by rw [mul_pow,ht,one_mul]
  have K : (n * Real.cos θ)^2 = ((τ*n)*(σ*Real.cos θ))^2 := by
    rw [mul_pow, H, mul_pow (τ*n), mul_pow σ, hs, one_mul]
  rw [normalA, offset, hp, hq, K, H, Real.sqrt_sq hn.le, Real.sqrt_sq (by positivity)]
  change 0 < (τ*n)^2 ∧ (τ*n)*(σ*Real.cos θ) / (τ*n) = σ*Real.cos θ ∧ n*t / (τ*n) = τ*t
  refine ⟨by positivity, mul_div_cancel_left₀ _ hn.ne', (div_eq_iff hn.ne').2 ?_⟩
  linear_combination -(n*t) * ht

private lemma analyticEval {F : ℝ → Input} {x : ℝ} (P : Raw)
    (hf : ∀ i, AnalyticAt ℝ (fun y => F y i) x) :
    AnalyticAt ℝ (fun y => eval (F y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C k => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.fun_mul (hf i)

private lemma analyticInp {θ n t z : ℝ → ℝ} {x : ℝ} (v : Input)
    (hθ : AnalyticAt ℝ θ x) (hn : AnalyticAt ℝ n x) (ht : AnalyticAt ℝ t x)
    (hz : AnalyticAt ℝ z x) :
    ∀ i, AnalyticAt ℝ (fun y => inp v (θ y) (n y) (t y) (z y) i) x := by
  intro i
  unfold inp
  split_ifs
  · exact hz
  · exact hn.fun_mul ht
  · exact (hn.fun_mul (Real.analyticAt_cos.comp hθ)).fun_mul analyticAt_const
  · exact (hn.fun_mul (Real.analyticAt_sin.comp hθ)).fun_mul analyticAt_const

/-- Clear all poles along a one-dimensional analytic family by a uniform power
of the denominator; only its nonzero points require equality. -/
private lemma analyticClear (P : Raw) (v : Input) (θ n t d z : ℝ → ℝ)
    (an : ∀ x : ℝ, AnalyticAt ℝ θ x ∧ AnalyticAt ℝ n x ∧
      AnalyticAt ℝ t x ∧ AnalyticAt ℝ d x ∧ AnalyticAt ℝ z x) :
    ∃ (k : ℕ) (g : ℝ → ℝ), AnalyticOnNhd ℝ g univ ∧
      ∀ x : ℝ, d x ≠ 0 →
       g x = d x ^ k * eval (inp v (θ x) (n x) (t x) (z x / d x)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun _ => c, fun _ _ => analyticAt_const, by simp⟩
  | add p q hp hq =>
    obtain ⟨i,f,hf,ef⟩ := hp
    obtain ⟨j,g,hg,eg⟩ := hq
    refine ⟨i+j, fun x => d x^j * f x + d x^i * g x, ?_, ?_⟩
    · intro x hx
      have hd := (an x).2.2.2.1
      exact ((hd.fun_pow j).fun_mul (hf x hx)).fun_add ((hd.fun_pow i).fun_mul (hg x hx))
    · intro x hx
      dsimp only
      rw [ef x hx, eg x hx, map_add]
      ring
  | mul_X p i hp =>
    obtain ⟨j,g,hg,eg⟩ := hp
    by_cases hi : i = 6
    · refine ⟨j+1, fun x => g x * z x, ?_, ?_⟩
      · intro x hx
        exact (hg x hx).fun_mul (an x).2.2.2.2
      · intro x hx
        dsimp only
        rw [eg x hx, map_mul, eval_X, hi]
        rw [show inp v (θ x) (n x) (t x) (z x / d x) 6 = z x / d x from rfl]
        field_simp
        ring
    · refine ⟨j, fun x => g x * inp v (θ x) (n x) (t x) 0 i, ?_, ?_⟩
      · intro x hx
        obtain ⟨hθ,hn,ht,_,_⟩ := an x
        exact (hg x hx).fun_mul (analyticInp v hθ hn ht analyticAt_const i)
      · intro x hx
        dsimp only
        rw [eg x hx, map_mul, eval_X, mul_assoc]
        simp only [inp, hi, if_false]

private def active (allCuts : Bool) (e a t : ℝ) : Prop :=
  allCuts = true ∨ (-(e+a) < t ∧ t < e+a)

private def annihilates (P : Raw) (allCuts : Bool) (e : ℝ) : Prop :=
  ∀ v : Input, 0 < eval v W → 0 < normalA v →
    active allCuts e (normalA v) (offset v) →
     eval (withValue v (reduced e (normalA v) (offset v))) P = 0

private def patch (allCuts : Bool) (e : ℝ) (ij : ChoicePair) : Prop :=
  ∃ (a₀ t₀ : ℝ), 0 < a₀ ∧ a₀ < 1 ∧ ∀ᶠ w : ℝ × ℝ in 𝓝 (a₀,t₀),
    active allCuts e w.1 w.2 ∧ w.1 * reduced e w.1 w.2 = rhs id e ij w.1 w.2

private lemma analyticRhs {a t : ℝ → ℝ} {x : ℝ} (e : ℝ) (ij : ChoicePair)
    (ha : AnalyticAt ℝ a x) (ht : AnalyticAt ℝ t x) :
    AnalyticAt ℝ (fun y => rhs id e ij (a y) (t y)) x := by
  let f := fun y => point (a y) (t y) 0
  have H (i : Fin 3) : AnalyticAt ℝ (fun y => f y i) x := by
    unfold f point
    split_ifs
    · exact ha
    · exact ht
    · exact analyticAt_const
  have h : AnalyticAt ℝ (fun y => eval (f y) (factor e ij)) x := by
    generalize factor e ij = P
    induction P using MvPolynomial.induction_on with
    | C k => simp only [eval_C]; exact analyticAt_const
    | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
    | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.fun_mul (H i)
  simpa only [f, eval_factor, mul_zero, zero_sub, neg_neg] using h.fun_neg

private def lnSeg (s e x : ℝ) := s + (e-s) * x
private lemma aSeg (s e x : ℝ) : AnalyticAt ℝ (lnSeg s e) x :=
  analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)

private lemma extended {P : Raw} {allCuts : Bool} {e : ℝ} {ij : ChoicePair}
    (hP : annihilates P allCuts e) (hpat : patch allCuts e ij)
    {v : Input} (hv : unitPair v)
    {θ : ℝ} (hθ : Real.cos θ ≠ 0) (n t σ τ : ℝ)
    (hs : σ^2 = 1) (ht : τ^2 = 1) :
    eval (inp v θ n t (rhs id e ij (σ*Real.cos θ) (τ*t) / (σ*Real.cos θ))) P = 0 := by
  obtain ⟨a₀,t₀,ha₀,h₁,hpat⟩ := hpat
  have cos0 : Real.cos (Real.arccos (σ*a₀)) = σ*a₀ := by
    have H : (σ*a₀)^2 < 1 := by rw [mul_pow, hs]; nlinarith
    apply Real.cos_arccos <;> nlinarith
  let Θ := lnSeg (Real.arccos (σ*a₀)) θ
  let N := lnSeg τ n
  let T := lnSeg (τ*t₀) t
  let A := fun x => σ*Real.cos (Θ x)
  let Y := fun x => τ*T x
  let Z := fun x => rhs id e ij (A x) (Y x)
  have aA : ∀ x, AnalyticAt ℝ A x :=
    fun x => analyticAt_const.fun_mul (Real.analyticAt_cos.comp (aSeg _ _ x))
  have aY : ∀ x, AnalyticAt ℝ Y x :=
    fun x => analyticAt_const.fun_mul (aSeg _ _ x)
  have A0 : A 0 = a₀ := by
    simp [A, Θ, lnSeg, cos0, ← mul_assoc, ← sq, hs]
  have Y0 : Y 0 = t₀ := by simp [Y, T, lnSeg, ← mul_assoc, ← sq, ht]
  obtain ⟨k,g,hg,eg⟩ := analyticClear P v Θ N T A Z
    (fun x => ⟨aSeg _ _ x, aSeg _ _ x, aSeg _ _ x, aA x, analyticRhs _ _ (aA x) (aY x)⟩)
  have g0 : g =ᶠ[𝓝 0] (fun _ => 0) := by
    have happ : Tendsto (fun x => (A x,Y x)) (𝓝 0) (𝓝 (a₀,t₀)) := by
      have hh := (aA 0).continuousAt.prodMk_nhds (aY 0).continuousAt
      simpa only [A0,Y0] using hh
    have ha : ∀ᶠ x in 𝓝 0, 0 < A x :=
      continuousAt_const.eventually_lt (aA 0).continuousAt (by simpa only [A0] using ha₀)
    have hN : ∀ᶠ x in 𝓝 0, 0 < τ*N x :=
      continuousAt_const.eventually_lt (continuousAt_const.mul (aSeg τ n 0).continuousAt)
        (by change 0 < τ * lnSeg τ n 0; simp [lnSeg, ← sq, ht])
    filter_upwards [happ.eventually hpat, ha, hN] with x hx hax hnx
    obtain ⟨hw,hna,hot⟩ := inorm hv σ τ hs ht hax hnx (T x) (Z x/A x)
    have hx1 : active allCuts e (A x) (Y x) := hx.1
    have hx2 : A x * reduced e (A x) (Y x) = Z x := hx.2
    have hvol : reduced e (A x) (Y x) = Z x / A x :=
      (eq_div_iff hax.ne').mpr (by rw [mul_comm, hx2])
    change normalA _ = A x at hna
    change offset _ = Y x at hot
    have hpe := hP _ hw (hna.symm ▸ hax) (by rwa [hna,hot])
    rw [hna,hot,hvol] at hpe
    have hm : withValue (inp v (Θ x) (N x) (T x) (Z x / A x)) (Z x / A x) =
        inp v (Θ x) (N x) (T x) (Z x / A x) := by
      funext i
      by_cases hi : i = 6 <;> simp [withValue, inp, hi]
    rw [hm] at hpe
    rw [eg x hax.ne', hpe, mul_zero]
  have gz := hg.eq_of_eventuallyEq (fun _ _ => analyticAt_const) g0
  have h1 : A 1 ≠ 0 := by
    have hs0 : σ ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
    simpa [A, Θ, lnSeg] using mul_ne_zero hs0 hθ
  have hfin := eg 1 h1
  rw [gz] at hfin
  have hzero := (mul_eq_zero.mp hfin.symm).resolve_left (pow_ne_zero _ h1)
  simpa [Z, A, Θ, N, T, Y, lnSeg] using hzero

private def low : ChoicePair := (some false, some true)
private def high : ChoicePair := (none, some false)
private def mix : ChoicePair := (some false, some false)
private def far : ChoicePair := (none, some true)
private def nilcut : ChoicePair := (some true, some true)
private def allcut : ChoicePair := (none,none)

private def inCase (e h : ℝ) (i : Option Bool) : Prop :=
  match i with
  | none => e < h
  | some true => h < -e
  | some false => -e < h ∧ h < e

private theorem caseCap {e a t : ℝ} (he : 0 < e) {i : Option Bool} (h : inCase e (t+a) i) :
    cap e a t = term id i e a t := by
  rw [cap_exact]
  rcases i with _|(_|_) <;> simp only [inCase] at h
  · rw [lower, max_eq_left (by linarith : -(t+a) ≤ -e), min_eq_right (by linarith : -e ≤ e)]
    rfl
  · rw [lower, max_eq_right (by linarith [h.2] : -e ≤ -(t+a)),
      min_eq_right (by linarith [h.1] : -(t+a) ≤ e)]
    rfl
  · rw [lower, min_eq_left (le_trans (by linarith : e ≤ -(t+a)) (le_max_right _ _))]
    rfl

private theorem openCase {e : ℝ} {i : Option Bool} {h : ℝ × ℝ → ℝ} (hc : Continuous h) :
    IsOpen {w | inCase e (h w) i} := by
  rcases i with _|(_|_)
  · exact isOpen_lt continuous_const hc
  · exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  · exact isOpen_lt hc continuous_const

private lemma mkPatch {e a t : ℝ} {c : Bool} {ij : ChoicePair}
    (he : 0 < e) (ha : 0 < a) (hla : a < 1)
    (ht : active c e a t) (h₁ : inCase e (t+a) ij.1) (h₂ : inCase e (t+-a) ij.2) :
    patch c e ij := by
  refine ⟨a,t,ha,hla,?_⟩
  have hc : IsOpen {w : ℝ × ℝ | active c e w.1 w.2} := by
    cases c
    · simp only [active, Bool.false_eq_true, false_or]
      exact (isOpen_lt ((continuous_const.add continuous_fst).neg) continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_const.add continuous_fst))
    · simp [active]
  have h1 := (openCase (e := e) (i := ij.1)
    (h := fun w => w.2+w.1) (by fun_prop)).eventually_mem (x := (a,t)) h₁
  have h2 := (openCase (e := e) (i := ij.2)
    (h := fun w => w.2+ -w.1) (by fun_prop)).eventually_mem (x := (a,t)) h₂
  have hp := (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_fst).eventually_mem (x := (a,t)) ha
  filter_upwards [hc.eventually_mem (x := (a,t)) ht, h1, h2, hp] with w H h h' hw
  change 0 < w.1 at hw
  refine ⟨H, ?_⟩
  rw [reduced, caseCap he (a := w.1) (t := w.2) (i := ij.1) h,
    caseCap he (a := -w.1) (t := w.2) (i := ij.2) h']
  simp only [rhs, id_eq]
  field_simp

private def tag : Fin 14 → ChoicePair × ℝ × ℝ :=
  ![(mix,1,-1),(low,1,-1),(high,-1,-1),(high,1,-1),(low,-1,-1),(far,1,-1),
    (nilcut,1,1),(allcut,1,1),
    (far,1,1),(high,-1,1),(low,1,1),(low,-1,1),(high,1,1),(mix,1,1)]

private lemma tags {e : ℝ} (he : 0 < e) (h1 : e < 1) (c : Bool) (i : Fin 14)
    (hi : c = true ∨ (i ≠ 6 ∧ i ≠ 7)) :
    patch c e (tag i).1 ∧ (tag i).2.1 ^ 2 = 1 ∧ (tag i).2.2 ^ 2 = 1 := by
  have hm : patch c e low := by
    apply mkPatch (a := (e+1)/2) (t := -(e+1)/2) he <;>
      (try simp only [active, low, inCase]) <;> first | linarith | constructor <;> linarith |
       right; constructor <;> linarith
  have hd : patch c e high := by
    apply mkPatch (a := (e+1)/2) (t := (e+1)/2) he <;>
      (try simp only [active, high, inCase]) <;> first | linarith | constructor <;> linarith |
       right; constructor <;> linarith
  have hs : patch c e mix := by
    apply mkPatch (a := e/2) (t := 0) he <;>
      (try simp only [active, mix, inCase]) <;> first | linarith | constructor <;> linarith |
       right; constructor <;> linarith
  have hf : patch c e far := by
    apply mkPatch (a := (e+1)/2) (t := 0) he <;>
      (try simp only [active, far, inCase]) <;> first | linarith |
       right; constructor <;> linarith
  have h0 (hc : c = true) : patch c e nilcut := by
    apply mkPatch (a := 1/2) (t := -2) he <;> simp [active, hc, nilcut, inCase] <;> linarith
  have h2 (hc : c = true) : patch c e allcut := by
    apply mkPatch (a := 1/2) (t := 2) he <;> simp [active, hc, allcut, inCase] <;> linarith
  fin_cases i <;> norm_num [tag] <;> first | assumption |
    apply h0; exact hi.resolve_right (by decide) |
    apply h2; exact hi.resolve_right (by decide)

/-- Numerators of the fourteen candidate branches with the common factor 2π²/a removed. -/
private def rows (e a t : ℝ) (i : Fin 14) : ℝ :=
  (tag i).2.1 * (term id (tag i).1.1 e ((tag i).2.1 * a) ((tag i).2.2 * t)
    - term id (tag i).1.2 e (-((tag i).2.1 * a)) ((tag i).2.2 * t))

set_option maxHeartbeats 3000000 in
private lemma sorted (e : ℝ) (he : 0 < e) (h1 : e < 1) :
    StrictMono (rows e (1/2) 20) := by
  have h2 : e^2 < 1 := pow_lt_one₀ he.le h1 (by decide)
  have h3 : e^3 < 1 := pow_lt_one₀ he.le h1 (by decide)
  have h4 : e^4 < 1 := pow_lt_one₀ he.le h1 (by decide)
  have h5 : e^5 < 1 := pow_lt_one₀ he.le h1 (by decide)
  have p3 : 0 < e^3 := by positivity
  have p4 : 0 < e^4 := by positivity
  have p5 : 0 < e^5 := by positivity
  have h53 : e^5 < e^3 := by
    simpa [← pow_add] using mul_lt_mul_of_pos_left h2 p3
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change ((1) * (term id (some false) e ((1)*(1/2)) ((-1)*20) - term id (some false) e (-((1)*(1/2))) ((-1)*20))) <
      ((1) * (term id (some false) e ((1)*(1/2)) ((-1)*20) - term id (some true) e (-((1)*(1/2))) ((-1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((1) * (term id (some false) e ((1)*(1/2)) ((-1)*20) - term id (some true) e (-((1)*(1/2))) ((-1)*20))) <
      ((-1) * (term id none e ((-1)*(1/2)) ((-1)*20) - term id (some false) e (-((-1)*(1/2))) ((-1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((-1) * (term id none e ((-1)*(1/2)) ((-1)*20) - term id (some false) e (-((-1)*(1/2))) ((-1)*20))) <
      ((1) * (term id none e ((1)*(1/2)) ((-1)*20) - term id (some false) e (-((1)*(1/2))) ((-1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((1) * (term id none e ((1)*(1/2)) ((-1)*20) - term id (some false) e (-((1)*(1/2))) ((-1)*20))) <
      ((-1) * (term id (some false) e ((-1)*(1/2)) ((-1)*20) - term id (some true) e (-((-1)*(1/2))) ((-1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((-1) * (term id (some false) e ((-1)*(1/2)) ((-1)*20) - term id (some true) e (-((-1)*(1/2))) ((-1)*20))) <
      ((1) * (term id none e ((1)*(1/2)) ((-1)*20) - term id (some true) e (-((1)*(1/2))) ((-1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((1) * (term id none e ((1)*(1/2)) ((-1)*20) - term id (some true) e (-((1)*(1/2))) ((-1)*20))) <
      ((1) * (term id (some true) e ((1)*(1/2)) ((1)*20) - term id (some true) e (-((1)*(1/2))) ((1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((1) * (term id (some true) e ((1)*(1/2)) ((1)*20) - term id (some true) e (-((1)*(1/2))) ((1)*20))) <
      ((1) * (term id none e ((1)*(1/2)) ((1)*20) - term id none e (-((1)*(1/2))) ((1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((1) * (term id none e ((1)*(1/2)) ((1)*20) - term id none e (-((1)*(1/2))) ((1)*20))) <
      ((1) * (term id none e ((1)*(1/2)) ((1)*20) - term id (some true) e (-((1)*(1/2))) ((1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((1) * (term id none e ((1)*(1/2)) ((1)*20) - term id (some true) e (-((1)*(1/2))) ((1)*20))) <
      ((-1) * (term id none e ((-1)*(1/2)) ((1)*20) - term id (some false) e (-((-1)*(1/2))) ((1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((-1) * (term id none e ((-1)*(1/2)) ((1)*20) - term id (some false) e (-((-1)*(1/2))) ((1)*20))) <
      ((1) * (term id (some false) e ((1)*(1/2)) ((1)*20) - term id (some true) e (-((1)*(1/2))) ((1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((1) * (term id (some false) e ((1)*(1/2)) ((1)*20) - term id (some true) e (-((1)*(1/2))) ((1)*20))) <
      ((-1) * (term id (some false) e ((-1)*(1/2)) ((1)*20) - term id (some true) e (-((-1)*(1/2))) ((1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((-1) * (term id (some false) e ((-1)*(1/2)) ((1)*20) - term id (some true) e (-((-1)*(1/2))) ((1)*20))) <
      ((1) * (term id none e ((1)*(1/2)) ((1)*20) - term id (some false) e (-((1)*(1/2))) ((1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]
  · change ((1) * (term id none e ((1)*(1/2)) ((1)*20) - term id (some false) e (-((1)*(1/2))) ((1)*20))) <
      ((1) * (term id (some false) e ((1)*(1/2)) ((1)*20) - term id (some false) e (-((1)*(1/2))) ((1)*20)))
    norm_num +decide [term, endpoint, prim]
    ring_nf
    linarith only [h2,h3,h4,h5,p3,p4,p5,h53]

private lemma specialize (P : Raw) (v : Input) (θ n t : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ degreeOf 6 P ∧
       ∀ z, p.eval z = eval (inp v θ n t z) P := by
  let σ : Equiv.Perm (Fin 7) := Equiv.swap 0 6
  have hs : σ 6 = 0 := by simp [σ]
  let g : Fin 6 → ℝ := fun i => inp v θ n t 0 (σ i.succ)
  refine ⟨Polynomial.map (eval g) (finSuccEquiv ℝ 6 (rename σ P)), ?_, ?_⟩
  · apply Polynomial.natDegree_map_le.trans
    rw [natDegree_finSuccEquiv]
    have hh := degreeOf_rename_of_injective (p := P) σ.injective 6
    rw [hs] at hh
    exact hh.le
  · intro z
    rw [← eval_eq_eval_mv_eval', eval_rename]
    have H : ((Fin.cons z g : Input) ∘ σ) = inp v θ n t z := by
      funext i
      fin_cases i <;> rfl
    rw [H]

private lemma cover (v : Input) (hp : 0 < v 0) (hq : 0 < v 3) :
    ∃ (u : Input) (θ n t : ℝ), unitPair u ∧ v = inp u θ n t (v 6) := by
  let A := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  let B := v 3 ^ 2 + v 4 ^ 2
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  let a := Real.sqrt A
  let b := Real.sqrt B
  let n := Real.sqrt (A+B)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hn : 0 < n := by unfold n; positivity
  have aa : a^2 = A := Real.sq_sqrt hA.le
  have bb : b^2 = B := Real.sq_sqrt hB.le
  have nn : n^2 = A+B := Real.sq_sqrt (by positivity)
  have ha1 : a/n ≤ 1 := by rw [div_le_iff₀ hn]; nlinarith
  let θ := Real.arccos (a/n)
  have hc : Real.cos θ = a/n := Real.cos_arccos (by linarith [div_pos ha hn]) ha1
  have hs : Real.sin θ = b/n := by
    rw [show θ = Real.arccos (a/n) from rfl, Real.sin_arccos,
      show 1 - (a/n)^2 = (b/n)^2 by field_simp; linarith, Real.sqrt_sq (by positivity)]
  let u : Input := fun i => if i.val < 3 then v i/a else v i/b
  refine ⟨u, θ, n, v 5/n, ?_, ?_⟩
  · constructor
    · change (v 0/a)^2 + (v 1/a)^2 + (v 2/a)^2 = 1
      field_simp
      exact aa.symm
    · change (v 3/b)^2 + (v 4/b)^2 = 1
      field_simp
      exact bb.symm
  · funext i
    fin_cases i <;> simp +decide [inp, u, hc, hs] <;> field_simp

private lemma rowContinuous (e : ℝ) (i : Fin 14) (A T : ℝ → ℝ)
    (hA : AnalyticAt ℝ A 0) (hT : AnalyticAt ℝ T 0) :
    ContinuousAt (fun x => rows e (A x) (T x) i) 0 := by
  let s := (tag i).2.1
  let d := (tag i).2.2
  have H := analyticRhs e (tag i).1 ((analyticAt_const (v := s)).fun_mul hA)
    ((analyticAt_const (v := d)).fun_mul hT)
  have heq : (fun x => rows e (A x) (T x) i) =
      fun x => s * rhs id e (tag i).1 (s*A x) (d*T x) / (2 * Real.pi ^ 2) := by
    funext x
    dsimp only [rows, s, d, rhs, id_eq]
    field_simp
  rw [heq]
  exact (continuousAt_const.mul H.continuousAt).div_const _

private lemma stable (e : ℝ) (he : 0 < e) (h1 : e < 1) (A T : ℝ → ℝ)
    (hA : AnalyticAt ℝ A 0) (hT : AnalyticAt ℝ T 0) (ha : A 0 = 1/2) (ht : T 0 = 20) :
    ∀ᶠ x in 𝓝 0, A x ≠ 0 ∧ StrictMono (rows e (A x) (T x)) := by
  apply Filter.Eventually.and (hA.continuousAt.eventually_ne (by rw [ha]; norm_num))
  simp only [Fin.strictMono_iff_lt_succ]
  apply Filter.eventually_all.mpr
  intro i
  exact (rowContinuous e i.castSucc A T hA hT).eventually_lt
    (rowContinuous e i.succ A T hA hT)
    (by simpa only [ha,ht] using Fin.strictMono_iff_lt_succ.mp (sorted e he h1) i)

private lemma specializeZero {P : Raw} {c : Bool} {e : ℝ} (he : 0 < e) (h1 : e < 1)
    (hP : annihilates P c e) {m : ℕ} (f : Fin m → Fin 14) (hf : Function.Injective f)
    (hg : ∀ i, c = true ∨ (f i ≠ 6 ∧ f i ≠ 7)) (hd : degreeOf 6 P < m)
    {v : Input} (hv : unitPair v) {θ t : ℝ} (ha : Real.cos θ ≠ 0)
    (hs : StrictMono (rows e (Real.cos θ) t)) (n z : ℝ) :
    eval (inp v θ n t z) P = 0 := by
  obtain ⟨p,hp,hpe⟩ := specialize P v θ n t
  let R : Fin m → ℝ := fun i => 2 * Real.pi ^ 2 / Real.cos θ * rows e (Real.cos θ) t (f i)
  have hi : Function.Injective R := by
    intro i j h
    exact hf (hs.injective (mul_left_cancel₀ (div_ne_zero (by positivity) ha) h))
  have hr (i : Fin m) : p.eval (R i) = 0 := by
    obtain ⟨hpat,hσ,hτ⟩ := tags he h1 c (f i) (hg i)
    let σ := (tag (f i)).2.1
    let τ := (tag (f i)).2.2
    have hσ0 : σ ≠ 0 := by
      change σ^2 = 1 at hσ
      intro hx
      rw [hx] at hσ
      norm_num at hσ
    have heq : R i = rhs id e (tag (f i)).1 (σ * Real.cos θ) (τ * t) / (σ * Real.cos θ) := by
      apply (eq_div_iff (mul_ne_zero hσ0 ha)).mpr
      dsimp only [R, rows, rhs, σ, τ, id_eq]
      field_simp
      ring_nf
      rw [hσ]
      ring
    rw [hpe, heq]
    exact extended hP hpat hv ha n t σ τ hσ hτ
  have hp0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hi hr
    (by rw [Fintype.card_fin]; exact lt_of_le_of_lt hp hd)
  rw [← hpe, hp0, Polynomial.eval_zero]

/-- Zero polynomials are detected on an open set.  We first use distinctness
of the continued branches near one test point, then analytically continue
the zero evaluations (holding the value coordinate fixed) back to any input. -/
private lemma lower_bound {P : Raw} {c : Bool} {e : ℝ} (he : 0 < e) (h1 : e < 1)
    (hp : P ≠ 0) (hP : annihilates P c e) {m : ℕ} (f : Fin m → Fin 14)
    (hf : Function.Injective f) (hg : ∀ i, c = true ∨ (f i ≠ 6 ∧ f i ≠ 7)) :
    m ≤ degreeOf 6 P := by
  by_contra! hd
  apply hp
  apply MvPolynomial.funext_set (fun _ => Ioi 0) (fun _ => Ioi_infinite 0)
  intro w hw
  rw [map_zero]
  obtain ⟨v,θ,n,t,hv,hw'⟩ := cover w (hw 0 (mem_univ _)) (hw 3 (mem_univ _))
  let Θ := lnSeg (Real.arccos (1/2)) θ
  let T := lnSeg 20 t
  let A := fun x => Real.cos (Θ x)
  let G := fun x => eval (inp v (Θ x) n (T x) (w 6)) P
  have ha : A 0 = 1/2 := by
    simp only [A, Θ, lnSeg, mul_zero, add_zero]
    apply Real.cos_arccos <;> norm_num
  have ht : T 0 = 20 := by simp [T, lnSeg]
  have hA : AnalyticAt ℝ A 0 := Real.analyticAt_cos.comp (aSeg _ _ _)
  have han : AnalyticOnNhd ℝ G univ := by
    intro x _
    exact analyticEval P (analyticInp v (aSeg _ _ x) analyticAt_const (aSeg _ _ x) analyticAt_const)
  have h0 : G =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [stable e he h1 A T hA (aSeg _ _ _) ha ht] with x hx
    exact specializeZero he h1 hP f hf hg hd hv hx.1 hx.2 n (w 6)
  have hz := congrFun (han.eq_of_eventuallyEq (fun _ _ => analyticAt_const) h0) 1
  simpa [G, Θ, T, lnSeg, ← hw'] using hz

/-- Sharp lower bound in the open offset range.  No hypothesis on the
polynomial at the exceptional direction is needed. -/
theorem lower12 (e : ℝ) (he : 0 < e) (h1 : e < 1) (P : Raw) (hp : P ≠ 0)
    (h : ∀ v : Input, 0 < eval v W → 0 < normalA v →
      (-(e + normalA v) < offset v ∧ offset v < e + normalA v) →
       eval (withValue v (reduced e (normalA v) (offset v))) P = 0) :
    12 ≤ degreeOf 6 P := by
  have hh : annihilates P false e := fun v hw ha ht =>
    h v hw ha (ht.resolve_left (by decide))
  let f : Fin 12 → Fin 14 := fun i =>
    ⟨if i.val < 6 then i.val else i.val + 2, by split_ifs <;> omega⟩
  apply lower_bound he h1 hp hh f
  · intro i j hij
    have H := congrArg Fin.val hij
    dsimp only [f] at H
    apply Fin.ext
    split_ifs at H <;> omega
  · intro i
    right
    exact (show ∀ j, f j ≠ 6 ∧ f j ≠ 7 by unfold f; decide) i

/-- Sharp lower bound when all offsets are admitted. -/
theorem lower14 (e : ℝ) (he : 0 < e) (h1 : e < 1) (P : Raw) (hp : P ≠ 0)
    (h : ∀ v : Input, 0 < eval v W → 0 < normalA v →
       eval (withValue v (reduced e (normalA v) (offset v))) P = 0) :
    14 ≤ degreeOf 6 P := by
  have hh : annihilates P true e := fun v hw ha _ => h v hw ha
  exact lower_bound he h1 hp hh id Function.injective_id (fun _ => Or.inl rfl)

#print axioms lower12
#print axioms lower14

end Arnold1987.TubeDegree
