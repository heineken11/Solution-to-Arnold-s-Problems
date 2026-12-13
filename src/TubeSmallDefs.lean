import TubeUniversal
import Mathlib.Tactic.FinCases

/-! Raw hyperplane coordinates and the open chamber of a single small cap. -/
noncomputable section
namespace Arnold1987.AllDims
open MvPolynomial
abbrev Param (h d : ℕ) := Fin 2 ⊕ Fin (2*(h+1)) ⊕ Fin (2*d)
variable {h d : ℕ}

def axialP {R : Type} (x : Param h d → R) := x (.inl 0)
def offsetC {R : Type} (x : Param h d → R) := x (.inl 1)

def firstQ (x : Param h d → ℝ) : Transverse (h+1) :=
  WithLp.toLp 2 (fun i => x (.inr (.inl i)))
def secondB (x : Param h d → ℝ) : Transverse d :=
  WithLp.toLp 2 (fun i => x (.inr (.inr i)))

def attachZ {R : Type} (x : Param h d → R) (z : R) : Idx h d → R :=
  Sum.elim (fun i => if i = 0 then axialP x else if i = 1 then offsetC x else z)
    (fun j => x (.inr j))

theorem attachZ_vec (x : Param h d → ℝ) (z : ℝ) :
    attachZ x z = vec (axialP x) (firstQ x) (secondB x) (offsetC x) z := by
  funext i
  rcases i with i|i|i
  · fin_cases i <;> rfl
  · rfl
  · rfl

def volumeFn (e : ℝ) (x : Param h d → ℝ) : ℝ :=
  cutAll e (axialP x) (firstQ x) (secondB x) (offsetC x)

def smallCap (e : ℝ) : Set (Param h d → ℝ) :=
  {x | let N := normAll (axialP x) (firstQ x) (secondB x)
       let a := aAll (axialP x) (firstQ x) (secondB x)
       let t := offsetC x / N
       0 < N ∧ 0 < a ∧ -e < t+a ∧ t+a < e ∧ t-a < -e}

end Arnold1987.AllDims
