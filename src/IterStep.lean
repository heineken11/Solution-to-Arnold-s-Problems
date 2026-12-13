import IterDefs
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

def crossMoment (R : ℝ) (K : Set (ℝ × E)) (i n : ℕ) (a : ℝ) (B : E →ₗ[ℝ] ℝ)
    (t : ℝ) (U : E → ℝ) : ℝ :=
  ∫ w : ℝ × E, if w ∈ K then
    (R+w.1) * (∫ v : ℝ, if |v| ≤ R+w.1 ∧ a*v + B w.2 ≤ t then
      v^i * ((R+w.1)^2-v^2)^n else 0) * U w.2 else 0

def piece {X : Type} {h : ℕ} (i : ℕ) (g : Transverse (h+1) → ℝ) (U : X → E → ℝ)
    (x : X) (w : Axis (h+1) × E) := (w.1.1^i * g w.1.2) * U x w.2
