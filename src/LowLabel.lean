import LowSort
open Real Set Function Filter Topology
noncomputable section
namespace ArnoldHyper

/-- Ordered lifts of the zeros, indexed so even labels cross upwards. -/
structure RootLabel (D : ℝ) (m : ℕ) (f : Space D) (u : ℤ → ℝ) : Prop where
  inc : StrictMono u
  step : ∀ i, u (i+2*m) = u i + 2*π
  root : ∀ x, f.fn x = 0 ↔ ∃ i, u i = x
  dir : ∀ i, 0 < deriv f.fn (u i) ↔ Even i

end ArnoldHyper
