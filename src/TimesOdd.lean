import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.Int.Parity

namespace Arnold1996

def OddTimes (t : ℝ) : Prop := ∃ q : ℤ, Odd q ∧ ∃ k : ℤ, (q : ℝ) * t = k

end Arnold1996
