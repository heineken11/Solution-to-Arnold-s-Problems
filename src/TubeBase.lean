import Arnold1987
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity

/-! Lebesgue measure on five Cartesian coordinates, grouped for Fubini. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric

abbrev D2 := ℝ × ℝ
abbrev D3 := ℝ × D2
abbrev D5 := D3 × D2

def sq3 (x : D3) : ℝ := x.1^2 + x.2.1^2 + x.2.2^2
def sq2 (y : D2) : ℝ := y.1^2 + y.2^2
def tubeFn (x : D3) (y : D2) : ℝ := (Real.sqrt (sq3 x) - 1)^2 + sq2 y
def tube (e : ℝ) : Set D5 := {w | tubeFn w.1 w.2 ≤ e^2}
def normalDot (v : Input) (x : D3) (y : D2) : ℝ :=
  (v 0*x.1 + v 1*x.2.1 + v 2*x.2.2) + (v 3*y.1 + v 4*y.2)
def sectionSet (e : ℝ) (v : Input) : Set D5 :=
  tube e ∩ {w | normalDot v w.1 w.2 ≤ v 5}
def cutVolume (e : ℝ) (v : Input) : ℝ := volume.real (sectionSet e v)

lemma s2_pos (y : D2) : 0 ≤ sq2 y := by unfold sq2; positivity
lemma s3_pos (x : D3) : 0 ≤ sq3 x := by unfold sq3; positivity

lemma bound2 (x R : ℝ) (hr : 0 ≤ R) (h : x^2 ≤ R^2) : |x| ≤ R := by
  exact le_of_sq_le_sq (by rwa [sq_abs]) hr

lemma sq3_le_norm (x : D3) (R : ℝ) (hr : 0 ≤ R) (h : sq3 x ≤ R^2) :
    ‖x‖ ≤ R := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  unfold sq3 at h
  have ha := sq_nonneg x.1
  have hb := sq_nonneg x.2.1
  have hc := sq_nonneg x.2.2
  exact ⟨bound2 _ _ hr (by linarith), bound2 _ _ hr (by linarith),
    bound2 _ _ hr (by linarith)⟩

lemma tube_bounds {e : ℝ} (he : 0 < e) {x : D3} {y : D2} (h : tubeFn x y ≤ e^2) :
    ‖x‖ ≤ 1 + e ∧ ‖y‖ ≤ 1 + e := by
  unfold tubeFn at h
  have hr := bound2 (Real.sqrt (sq3 x) - 1) e he.le (by linarith [s2_pos y])
  have hx : Real.sqrt (sq3 x) ≤ 1 + e := by linarith [(abs_le.mp hr).2]
  refine ⟨sq3_le_norm _ _ (by linarith) ?_, ?_⟩
  · rw [← Real.sq_sqrt (s3_pos x)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  · have hy : sq2 y ≤ e^2 := by linarith [sq_nonneg (Real.sqrt (sq3 x) - 1)]
    unfold sq2 at hy
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    apply le_trans _ (show e ≤ 1+e by linarith)
    exact max_le (bound2 _ _ he.le (by linarith [sq_nonneg y.2]))
      (bound2 _ _ he.le (by linarith [sq_nonneg y.1]))

lemma compact_of_box {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {s : Set E} (R : ℝ) (hc : IsClosed s) (h : ∀ x ∈ s, ‖x‖ ≤ R) : IsCompact s := by
  apply (isCompact_closedBall (0:E) R).of_isClosed_subset hc
  intro x hx
  simpa only [Metric.mem_closedBall, dist_zero_right] using h x hx

theorem tube_compact {e : ℝ} (he : 0 < e) : IsCompact (tube e) := by
  apply compact_of_box (1+e)
  · unfold tube tubeFn sq2 sq3
    exact isClosed_le (by fun_prop) continuous_const
  · intro w hw
    rw [Prod.norm_def]
    exact max_le_iff.mpr (tube_bounds he hw)

theorem section_compact {e : ℝ} (he : 0 < e) (v : Input) : IsCompact (sectionSet e v) := by
  unfold sectionSet normalDot
  exact (tube_compact he).inter_right (isClosed_le (by fun_prop) continuous_const)

lemma ind_integrable {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (p : E → Prop) [DecidablePred p] (f : E → ℝ) (R : ℝ) (hc : IsClosed {w | p w})
    (hb : ∀ w, p w → ‖w‖ ≤ R) (hf : Continuous f) :
    Integrable (fun w => if p w then f w else 0) := by
  have hk := compact_of_box R hc hb
  have h : Integrable ({w | p w}.indicator f) :=
    (hf.continuousOn.integrableOn_compact hk).integrable_indicator hc.measurableSet
  exact h.congr (Filter.Eventually.of_forall (fun w => by
    by_cases hw : p w <;> simp [Set.indicator, hw]))

/-- Weight before changing the axis of the auxiliary three-ball. -/
def weight (e a b t : ℝ) (x : D3) : ℝ :=
  if sq3 x ≤ e^2 then (1+x.1) * max (t+a*(1+x.1)+b*x.2.1) 0 else 0

def tilted (e a b t : ℝ) (x : D3) : ℝ :=
  if sq3 x ≤ e^2 then (1+a*x.1+b*x.2.1)*max (t+a+x.1) 0 else 0

lemma weight_integrable {e : ℝ} (he : 0 < e) (a b t : ℝ) :
    Integrable (weight e a b t) := by
  apply ind_integrable (fun w : D3 => sq3 w ≤ e^2)
    (fun x => (1+x.1) * max (t+a*(1+x.1)+b*x.2.1) 0) e
  · unfold sq3; exact isClosed_le (by fun_prop) continuous_const
  · exact fun w h => sq3_le_norm w e he.le h
  · fun_prop

lemma tilted_integrable {e : ℝ} (he : 0 < e) (a b t : ℝ) :
    Integrable (tilted e a b t) := by
  apply ind_integrable (fun w : D3 => sq3 w ≤ e^2)
    (fun x => (1+a*x.1+b*x.2.1) * max (t+a+x.1) 0) e
  · unfold sq3; exact isClosed_le (by fun_prop) continuous_const
  · exact fun w h => sq3_le_norm w e he.le h
  · fun_prop
end Arnold1987
