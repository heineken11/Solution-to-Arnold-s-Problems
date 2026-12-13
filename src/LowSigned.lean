import LowClass
import LowLabel
open Real Set Function Filter Topology
noncomputable section
namespace ArnoldHyper

def signedProduct (m : ℕ) (u : ℤ → ℝ) (x : ℝ) :=
  -∏ i : Fin (2*m), Real.sin ((x-u i)/2)

end ArnoldHyper
