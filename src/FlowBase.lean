import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The complete flow of Problem 1996–21 and its reversible sample maps -/
noncomputable section
namespace Arnold1996
open scoped Real

def lam (x : ℝ) : ℂ :=
  -(Real.cos (π*x) : ℂ) + (2*π*x : ℝ) * Complex.I

def phi (t : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, Complex.exp (t * lam p.1) * p.2)

def reflectX (q : ℤ) (p : ℝ × ℂ) : ℝ × ℂ := ((q : ℝ)-p.1, p.2)

@[simp] theorem lam_re (x : ℝ) : (lam x).re = -Real.cos (π*x) := by simp [lam, -Complex.ofReal_cos]
@[simp] theorem lam_im (x : ℝ) : (lam x).im = 2*π*x := by simp [lam, -Complex.ofReal_cos]

@[simp] theorem phi_fst (t : ℝ) (p : ℝ × ℂ) : (phi t p).1 = p.1 := rfl
@[simp] theorem phi_axis (t x : ℝ) : phi t (x, 0) = (x, 0) := by simp [phi]

theorem phi_add (s t : ℝ) (p : ℝ × ℂ) : phi (s+t) p = phi s (phi t p) := by
  simp [phi, add_mul, Complex.exp_add, mul_assoc]

@[simp] theorem phi_zero (p : ℝ × ℂ) : phi 0 p = p := by simp [phi]

theorem phi_norm (t : ℝ) (p : ℝ × ℂ) :
    ‖(phi t p).2‖ = Real.exp (t * (-Real.cos (π*p.1))) * ‖p.2‖ := by
  simp [phi, Complex.norm_exp]

theorem reflect_inv (q : ℤ) : Function.Involutive (reflectX q) := by
  intro p
  simp [reflectX]

theorem lam_reflect {q : ℤ} (hq : Odd q) (x : ℝ) :
    lam (q-x) = -lam x + (q : ℂ)*(2*π*Complex.I) := by
  have hc : Real.cos (π * ((q : ℝ) - x)) = -Real.cos (π*x) := by
    obtain ⟨k, rfl⟩ := hq
    rw [show π * (((2*k+1 : ℤ) : ℝ) - x) = π - π*x + (k : ℝ)*(2*π) by
          push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
  unfold lam
  rw [hc]
  push_cast
  ring

theorem reflect_reverse {q : ℤ} {t : ℝ} (hq : Odd q)
    (ht : ∃ k : ℤ, (q : ℝ)*t = k) (p : ℝ × ℂ) :
    reflectX q (phi t p) = phi (-t) (reflectX q p) := by
  obtain ⟨k, hk⟩ := ht
  have hk' : (q : ℂ)*t = k := by exact_mod_cast hk
  refine Prod.ext rfl ?_
  change Complex.exp (t * lam p.1) * p.2 =
    Complex.exp ((↑(-t) : ℂ) * lam ((q : ℝ)-p.1)) * p.2
  rw [lam_reflect hq, Complex.ofReal_neg,
    show -(t : ℂ)*(-lam p.1 + (q : ℂ)*(2*π*Complex.I)) =
      t * lam p.1 + ((-k : ℤ) : ℂ)*(2*π*Complex.I) by
      rw [Int.cast_neg, ← hk']; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
end Arnold1996
