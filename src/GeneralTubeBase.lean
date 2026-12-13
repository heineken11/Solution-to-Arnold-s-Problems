import TubeSlice
import Rotate
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Tube around the unit two-sphere with arbitrary even transverse dimension. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

/-- The two-dimensional angular density is constant. The transverse ball
in dimension 2d contributes the integer power d. -/
def capD (d : ℕ) (e a t : ℝ) :=
  ∫ s in lower e a t..e, (e^2-s^2)^d * (1+a*s) * (t+a+s)

def reducedD (d : ℕ) (K e a t : ℝ) :=
  2*Real.pi*K/a*(capD d e a t - capD d e (-a) t)

abbrev Transverse (d : ℕ) := EuclideanSpace ℝ (Fin (2*d))

def unitBallD (d : ℕ) : ℝ := volume.real (closedBall (0 : Transverse d) 1)

def tubeD (d : ℕ) (e : ℝ) : Set (D3 × Transverse d) :=
  {w | (Real.sqrt (sq3 w.1) - 1)^2 + ‖w.2‖^2 ≤ e^2}

def cutVolumeD (d : ℕ) (e p q r : ℝ) (b : Transverse d) (c : ℝ) :=
  volume.real (tubeD d e ∩
    {w | p*w.1.1 + q*w.1.2.1 + r*w.1.2.2 + ⟪b,w.2⟫ ≤ c})

def upperVolumeD (d : ℕ) (e p q r : ℝ) (b : Transverse d) (c : ℝ) :=
  volume.real (tubeD d e ∩
    {w | c ≤ p*w.1.1 + q*w.1.2.1 + r*w.1.2.2 + ⟪b,w.2⟫})

end Arnold1987
