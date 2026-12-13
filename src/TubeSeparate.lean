import TubeUniversal
import Mathlib.Tactic.FinCases
noncomputable section
namespace Arnold1987.AllDims

def rows (M T : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (i : Fin 14) (a t : ℝ) : ℝ :=
  ![M a t, M a (-t), -M (-a) t, -M (-a) (-t), C a - M a t, C a - M a (-t),
    C a + M (-a) t, C a + M (-a) (-t), T a t, T a (-t), M a t - M (-a) t,
    M a (-t) - M (-a) (-t), 0, C a] i

set_option maxHeartbeats 5000000 in
theorem rows_separate (M T : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (e : ℝ)
    (hc : C 0 = 0) (hx : M 0 0 ≠ 0) (hm : M 0 (-e) = 0) (hp : M 0 e ≠ 0)
    (ht : T 0 0 = 0) (htp : T 0 e ≠ 0) (htm : T 0 (-e) = -T 0 e)
    (hr : 0 < M (e/4) (-(e/4)) - M (-(e/4)) (-(e/4)))
    (hs : M (e/4) (-(e/4)) - M (-(e/4)) (-(e/4)) < M (e/4) (e/4) - M (-(e/4)) (e/4))
    (hu : M (e/4) (e/4) - M (-(e/4)) (e/4) < C (e/4)) :
    ∀ i j, i ≠ j → ∃ a t, rows M T C i a t ≠ rows M T C j a t := by
  intro i j hij
  by_contra! h
  have hn : M 0 0 ≠ -M 0 0 := by intro h'; apply hx; linarith only [h']
  have hn' : T 0 e ≠ -T 0 e := by intro h'; apply htp; linarith only [h']
  have h₀ := h 0 0
  have h₁ := h 0 e
  have h₂ := h (e/4) (e/4)
  clear h
  fin_cases i <;> fin_cases j
  all_goals simp [rows,hc,hx,hx.symm,hn,hn.symm,ht] at h₀ hij
  all_goals simp [rows,hc,hm,hp,hp.symm,htp,htp.symm,htm,hn',hn'.symm] at h₁
  all_goals simp [rows] at h₂
  all_goals linarith only [hr,hs,hu,h₂]

#print axioms rows_separate
end Arnold1987.AllDims
