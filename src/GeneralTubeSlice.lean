import GeneralTubeBase
import Mathlib.Tactic.FinCases

/-! Polynomial densities on half-ball slices. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric MvPolynomial
open scoped RealInnerProductSpace
variable {d : ℕ}

abbrev Poly4 := MvPolynomial (Fin 4) ℝ

def poly4arg (a t s z : ℝ) : Fin 4 → ℝ := ![a,t,s,z]

def polySlice (P : Poly4) (e a t : ℝ) (b : Transverse d) (w : ℝ × Transverse d) :=
  if w.1^2 + ‖w.2‖^2 ≤ e^2 ∧ -(t+a) ≤ w.1 then
    eval (poly4arg a t w.1 ⟪b,w.2⟫) P else 0

lemma polySlice_bound {e : ℝ} (he : 0 < e) (w : ℝ × Transverse d)
    (h : w.1^2 + ‖w.2‖^2 ≤ e^2) : ‖w‖ ≤ e := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (bound2 _ _ he.le (by linarith [sq_nonneg ‖w.2‖]))
    (le_of_sq_le_sq (by linarith [sq_nonneg w.1]) he.le)

theorem polySlice_integrable (P : Poly4) {e : ℝ} (he : 0 < e) (a t : ℝ)
    (b : Transverse d) : Integrable (polySlice P e a t b) := by
  apply ind_integrable (fun w : ℝ × Transverse d => w.1^2+‖w.2‖^2 ≤ e^2 ∧ -(t+a) ≤ w.1)
    (fun w => eval (poly4arg a t w.1 ⟪b,w.2⟫) P) e
  · exact (isClosed_le (f := fun w : ℝ × Transverse d => w.1^2 + ‖w.2‖^2) (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const continuous_fst)
  · exact fun w h => polySlice_bound he w h.1
  induction P using MvPolynomial.induction_on with
  | C k => simp only [eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    apply hp.mul
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_const.inner continuous_snd

end Arnold1987
