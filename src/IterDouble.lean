import IterDefs

/-! A twice-lifted tube around a product of two even spheres. -/
noncomputable section
namespace Arnold1987.Iter
open Set

abbrev Ambient (h d f : ℕ) := Axis (h+1) × (Transverse (d+1) × Transverse f)

def doubleTube (h d f : ℕ) (ρ δ : ℝ) : Set (Ambient h d f) :=
  lift h 1 {w | ((w.1,w.2.1),w.2.2) ∈ lift d ρ (ball f δ)}

end Arnold1987.Iter
