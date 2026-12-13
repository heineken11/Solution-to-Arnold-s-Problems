import TubeIrreducible
import TubeGeometry
import GeneralTubeGeometry

noncomputable section
namespace Arnold1987.Boundary
open MvPolynomial Set

/-- Cartesian coordinates of the five-dimensional tube, embedded into ℂ⁵. -/
def real5 (w : D5) : Option (Idx 1 0) → ℂ :=
  fun i => i.elim (w.2.1:ℂ) (Sum.elim ![(w.1.1:ℂ), (w.1.2.1:ℂ), (w.1.2.2:ℂ)]
    (fun _ => (w.2.2:ℂ)))

lemma eval_real5 (e : ℝ) (w : D5) :
    eval (real5 w) (quartic 1 0 e) = (tubeQuartic e w : ℂ) := by
  simp [quartic,real5,Fin.sum_univ_succ,tubeQuartic,sq3,sq2]
  ring

theorem irreducible_boundary5 {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    Irreducible (quartic 1 0 e) ∧
    frontier (tube e) = {w | eval (real5 w) (quartic 1 0 e) = 0} := by
  refine ⟨quartic_irreducible _ _ (by exact_mod_cast he.ne'), ?_⟩
  ext w
  rw [tube_boundary he he1]
  simp [eval_real5]

/-- Cartesian coordinates of the real two-block tube, embedded into complex space. -/
def coordinates {h d : ℕ} (w : XY h (d+1)) :
    Option (Idx (2*h+1) (2*d)) → ℂ :=
  fun i => i.elim (w.2 0:ℂ)
    (Sum.elim (Fin.cons (w.1.1:ℂ) (fun j => (w.1.2 j:ℂ))) (fun j => (w.2 j.succ:ℂ)))

lemma eval_coordinates {h d : ℕ} (e : ℝ) (w : XY h (d+1)) :
    eval (coordinates w) (quartic (2*h+1) (2*d) e) = (All.tubeQuartic h (d+1) e w : ℂ) := by
  have hc : ‖w.2‖^2 = (w.2 0)^2 + ∑ j : Fin (2*d+1), (w.2 j.succ)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ j : Fin (2*d+1+1), ‖w.2 j‖^2) = _
    rw [Fin.sum_univ_succ]
    simp
  have hx : (∑ i : Fin (2*h+1+2), coordinates w (some (.inl i)) ^ 2) =
      (All.sqA w.1 : ℂ) := by
    rw [Fin.sum_univ_succ,All.sqA,EuclideanSpace.norm_sq_eq]
    simp [coordinates]
    rfl
  simp only [quartic, map_sub, map_pow, map_add, map_one, map_mul, eval_C,
    eval_X,eval_sum,hx,All.tubeQuartic,All.sqE,hc]
  simp [coordinates]
  ring

theorem irreducible_boundary (h d : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    Irreducible (quartic (2*h+1) (2*d) e) ∧
    frontier (tubeAll h (d+1) e) =
      {w | eval (coordinates w) (quartic (2*h+1) (2*d) e) = 0} := by
  refine ⟨quartic_irreducible _ _ (by exact_mod_cast he.ne'), ?_⟩
  ext w
  rw [All.tube_boundary h (d+1) he he1]
  simp [eval_coordinates]

#print axioms irreducible_boundary5
#print axioms irreducible_boundary

end Arnold1987.Boundary
