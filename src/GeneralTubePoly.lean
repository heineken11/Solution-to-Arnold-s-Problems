import GeneralTubeBase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Polynomial integration of the section weights in every even transverse
dimension. No bound on the exponent is used. -/
noncomputable section
namespace Arnold1987.Higher
open MeasureTheory MvPolynomial

/-- Integrate a monomial against a power of the squared disk radius. -/
def mom (e : ℝ) (L : Poly) : ℕ → ℕ → Poly
  | 0, k => (C (e^(k+1)) - L^(k+1)) * C ((k:ℝ)+1)⁻¹
  | d+1, k => C (e^2) * mom e L d k - mom e L d (k+2)

lemma eval_mom (e : ℝ) (L : Poly) (w : Fin 3 → ℝ) (d k : ℕ) :
    eval w (mom e L d k) =
    ∫ s in eval w L..e, (e^2-s^2)^d * s^k := by
  induction d generalizing k with
  | zero =>
    simp only [mom,map_mul,map_sub,map_pow,eval_C,pow_zero,one_mul,integral_pow,div_eq_mul_inv]
  | succ d ih =>
    rw [mom,map_sub,map_mul,eval_C,ih,ih,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro x _
      simp only [pow_succ]
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

def expr (e : ℝ) (a t : Poly) (i : Option Bool) (d : ℕ) : Poly :=
  let L := endpoint i (C e) a t
  (t+a)*mom e L d 0 + (1+a*(t+a))*mom e L d 1 + a*mom e L d 2

def integralBranch (d : ℕ) (e a t : ℝ) (i : Option Bool) :=
  ∫ s in endpoint i e a t..e, (e^2-s^2)^d * (1+a*s) * (t+a+s)

lemma eval_expr (e : ℝ) (a t : Poly) (i : Option Bool) (d : ℕ) (w : Fin 3 → ℝ) :
    eval w (expr e a t i d) = integralBranch d e (eval w a) (eval w t) i := by
  have he : eval w (endpoint i (C e) a t) = endpoint i e (eval w a) (eval w t) := by
    unfold endpoint
    split_ifs <;> simp only [eval_C,map_neg,map_add]
  simp only [expr, map_add,map_mul,map_one,eval_mom,he,integralBranch]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add,
    ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro x _
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

def lin (d : ℕ) (K e : ℝ) (ij : ChoicePair) : Poly :=
  X 0 * X 2 - C (2*Real.pi*K) *
    (expr e (X 0) (X 1) ij.1 d - expr e (-X 0) (X 1) ij.2 d)

def val (d : ℕ) (K e a t : ℝ) (ij : ChoicePair) : ℝ :=
  2*Real.pi*K*(integralBranch d e a t ij.1 - integralBranch d e (-a) t ij.2)

lemma eval_lin (d : ℕ) (K e a t z : ℝ) (ij : ChoicePair) :
    eval (point a t z) (lin d K e ij) = a*z - val d K e a t ij := by
  simp only [lin, val, map_sub, map_mul, eval_C, eval_expr, map_neg, eval_X]
  rfl

def cert (d : ℕ) (K e : ℝ) := ∏ ij : ChoicePair, lin d K e ij

theorem cert_zero (d : ℕ) (K e a t z : ℝ) (hz : a ≠ 0 → z = reducedD d K e a t) :
    eval (point a t z) (cert d K e) = 0 := by
  obtain ⟨i,hi⟩ := lower_choice e a t
  obtain ⟨j,hj⟩ := lower_choice e (-a) t
  rw [cert,eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (i,j))
  rw [eval_lin]
  have hp : integralBranch d e a t i = capD d e a t := by unfold integralBranch capD; rw [hi]
  have hm : integralBranch d e (-a) t j = capD d e (-a) t := by unfold integralBranch capD; rw [hj]
  simp only [val, hp, hm]
  by_cases ha : a = 0
  · simp [ha]
  rw [hz ha,reducedD]
  field_simp
  ring

lemma test (d : ℕ) (K e : ℝ) :
    ∃ z, eval (point 1 0 z) (cert d K e) ≠ 0 ∧ eval (point (-1) 0 z) (cert d K e) ≠ 0 := by
  obtain ⟨z,hz⟩ := ((Set.finite_range (val d K e 1 0)).union
    (Set.finite_range (fun ij => -val d K e (-1) 0 ij))).exists_notMem
  refine ⟨z, ?_, ?_⟩
  · rw [cert, eval_prod, Finset.prod_ne_zero_iff]
    intro ij _ h
    rw [eval_lin] at h
    exact hz (Or.inl ⟨ij, by linarith⟩)
  · rw [cert, eval_prod, Finset.prod_ne_zero_iff]
    intro ij _ h
    rw [eval_lin] at h
    exact hz (Or.inr ⟨ij, by linarith⟩)

#print axioms cert_zero
end Arnold1987.Higher
