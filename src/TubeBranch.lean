import TubeFamily
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness

/-! Polynomial numerators for the three possible positions of one cap. -/
noncomputable section
namespace Arnold1987.AllDims
open MeasureTheory MvPolynomial Filter Topology
variable {h d : ℕ} {e : ℝ}

def IsPoly (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ P : Poly, ∀ a t, f a t = eval (point a t 0) P

def part (M T : ℝ → ℝ → ℝ) (e a t : ℝ) : ℝ :=
  if t+a ≤ -e then 0 else if e ≤ t+a then T a t else M a t

def value (M T : ℝ → ℝ → ℝ) (e a t : ℝ) : ℝ :=
  part M T e a t - part M T e (-a) t

structure Caps (h d : ℕ) (e : ℝ) where
  M : ℝ → ℝ → ℝ
  T : ℝ → ℝ → ℝ
  mp : IsPoly M
  tp : IsPoly T
  mid : ∀ a t (b : Transverse d), a^2+‖b‖^2=1 → -e ≤ t+a → t+a ≤ e →
    M a t = radialFactor h * (∫ y, polySlice (polyAll h) e a t b y)
  full : ∀ a t (b : Transverse d), a^2+‖b‖^2=1 → e ≤ t+a →
    T a t = radialFactor h * (∫ y, polySlice (polyAll h) e a t b y)

def mass (h d : ℕ) (e a : ℝ) := a^(2*h+1)*volume.real (tubeAll h d e)
