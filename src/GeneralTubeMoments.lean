import GeneralTubeSlice
import GeneralTubePoly
import TransverseMoments

/-! Arbitrary polynomial densities on tilted caps. The clipped lower limit
is supplied as a polynomial, so the result works on each polynomial branch. -/
noncomputable section
namespace Arnold1987.Higher
open MeasureTheory Set MvPolynomial
open scoped RealInnerProductSpace
variable {d : ℕ}

private lemma eval4 (u : Fin 4 →₀ ℕ) (c a t s z : ℝ) :
    eval (poly4arg a t s z) (monomial u c) =
       c * a ^ u 0 * t ^ u 1 * s ^ u 2 * z ^ u 3 := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ, poly4arg, mul_assoc]

private lemma slice4 {e : ℝ} (he : 0 < e) (u : Fin 4 →₀ ℕ) (c a t : ℝ)
    (b : Transverse d) :
    (∫ y, polySlice (monomial u c) e a t b y) =
      c * a ^ u 0 * t ^ u 1 * ∫ s : ℝ,
        if -(t+a) ≤ s then s ^ u 2 * tmoment b (e^2-s^2) (u 3) else 0 := by
  rw [Measure.volume_eq_prod ℝ (Transverse d),
    integral_prod _ (polySlice_integrable _ he a t b), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  by_cases h : -(t+a) ≤ s
  · rw [if_pos h, ← mul_assoc, tmoment, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    have hh : s^2+‖y‖^2 ≤ e^2 ↔ ‖y‖^2 ≤ e^2-s^2 := by constructor <;> intro <;> linarith
    simp only [polySlice, eval4, h, hh, and_true]
    split <;> simp
  · simp only [polySlice, h, and_false, if_false, mul_zero, integral_zero]

private lemma clip4 {e : ℝ} (he : 0 < e) (a t s : ℝ) (k n : ℕ) (hn : 0 < n) :
    (if -(t+a) ≤ s then s^k * (max (e^2-s^2) 0)^n else 0) =
      (Icc (lower e a t) e).indicator (fun u => (e^2-u^2)^n * u^k) s := by
  by_cases hs : s ∈ Icc (lower e a t) e
  · rw [indicator_of_mem hs]
    obtain ⟨hl,hu⟩ := hs
    by_cases h : s = e
    · subst s; simp [zero_pow hn.ne']
    have hlow : max (-e) (-(t+a)) ≤ s :=
      (min_le_iff.mp hl).resolve_left (not_le_of_gt (lt_of_le_of_ne hu h))
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlow
    have hpos : 0 ≤ e^2-s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ e+s by linarith)]
    rw [if_pos h₂, max_eq_left hpos, mul_comm]
  rw [indicator_of_notMem hs]
  split
  next h =>
    have hneg : e^2-s^2 ≤ 0 := by
      by_contra! hpos
      have h' := abs_le.mp (bound2 s e he.le (by linarith))
      exact hs ⟨min_le_of_right_le (max_le h'.1 h), h'.2⟩
    rw [max_eq_right hneg, zero_pow hn.ne', mul_zero]
  next => rfl

private lemma integral_even4 (hd : 0 < d) {e : ℝ} (he : 0 < e) (a t : ℝ)
    (b : Transverse d) (hu : a^2+‖b‖^2 = 1) (k i : ℕ) :
    (∫ s : ℝ, if -(t+a) ≤ s then s ^ k * tmoment b (e^2-s^2) (2*i) else 0) =
      (unitCoeff hd i * (1-a^2)^i) * ∫ s in lower e a t..e, (e^2-s^2)^(d+i) * s^k := by
  rw [intervalIntegral.integral_of_le (show lower e a t ≤ e from min_le_left _ _),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc,
      ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [tmoment_even hd b hu, ← clip4 he a t s k (d+i) (by omega)]
  split <;> ring

/-- After normalizing the tilt and choosing any polynomial branch for the clipped
endpoint, the entire cap integral is polynomial in the same parameters. -/
theorem polySlice_poly (hd : 0 < d) {e : ℝ} (he : 0 < e)
    (P : Poly4) (A T L : Poly) :
    ∃ Q : Poly, ∀ (w : Fin 3 → ℝ) (b : Transverse d),
      eval w A ^ 2 + ‖b‖ ^ 2 = 1 →
      eval w L = lower e (eval w A) (eval w T) →
      eval w Q = ∫ y, polySlice P e (eval w A) (eval w T) b y := by
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    rcases Nat.even_or_odd (u 3) with ⟨i,hi⟩|hi
    · rw [← two_mul] at hi
      refine ⟨(C c * A ^ u 0 * T ^ u 1) *
        (C (unitCoeff hd i) * (1-A^2)^i * mom e L (d+i) (u 2)), ?_⟩
      intro w b hu hl
      rw [slice4 he, hi, integral_even4 hd he _ _ _ hu]
      simp only [map_mul, map_pow, map_sub, map_one, eval_C, eval_mom, hl]
    · refine ⟨0, ?_⟩
      intro w b _ _
      rw [slice4 he]
      simp [tmoment_odd _ _ hi]
  | add P R ihP ihR =>
    obtain ⟨Q,hQ⟩ := ihP
    obtain ⟨S,hS⟩ := ihR
    refine ⟨Q+S, ?_⟩
    intro w b hu hl
    rw [map_add, hQ w b hu hl, hS w b hu hl,
      ← integral_add (polySlice_integrable P he _ _ b) (polySlice_integrable R he _ _ b)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [polySlice, map_add]
    split <;> simp

#print axioms polySlice_poly
end Arnold1987.Higher
