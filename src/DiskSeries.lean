import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.Basic

/-! Operator-valued analytic summation of a sequence of bounded functionals. -/
noncomputable section
namespace ArnoldGerms.Disk.Series
open scoped NNReal ENNReal
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  (c : ℕ → A →L[ℂ] ℂ)

def operators : FormalMultilinearSeries ℂ A (A →L[ℂ] A) := fun n =>
  (ContinuousLinearMap.smulRightL ℂ A A (c n)).compContinuousMultilinearMap
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n A)

omit [CompleteSpace A] in
lemma radius (hc : ∀ n, ‖c n‖ ≤ 1) : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (operators c).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ (max 1 ‖(1:A)‖)
  intro n
  have hn : ‖ContinuousLinearMap.smulRightL ℂ A A (c n)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [ContinuousLinearMap.norm_smulRightL_apply]
    exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)
  simp only [NNReal.coe_one, one_pow, mul_one, operators]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans
    ContinuousMultilinearMap.norm_mkPiAlgebraFin_le

omit [CompleteSpace A] in
lemma mem (hc : ∀ n, ‖c n‖ ≤ 1) {x : A} (hx : ‖x‖ < 1) :
    x ∈ EMetric.ball 0 (operators c).radius := by
  apply EMetric.ball_subset_ball (radius c hc)
  rw [Metric.emetric_ball_nnreal]
  simpa [Metric.mem_ball] using hx

lemma analytic (hc : ∀ n, ‖c n‖ ≤ 1) {x : A} (hx : ‖x‖ < 1) :
    AnalyticAt ℂ (operators c).sum x := by
  have hr : 0 < (operators c).radius := lt_of_lt_of_le (by simp) (radius c hc)
  exact ((operators c).hasFPowerSeriesOnBall hr).analyticAt_of_mem (mem c hc hx)

lemma hasSum (hc : ∀ n, ‖c n‖ ≤ 1) {x : A} (hx : ‖x‖ < 1) (y : A) :
    HasSum (fun n => c n y • x^n) ((operators c).sum x y) := by
  have h := ((operators c).hasSum (mem c hc hx)).mapL (ContinuousLinearMap.apply ℂ A y)
  convert h using 1
  funext n
  change c n y • x^n =
    c n y • ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ n A) (fun _ => x))
  rw [ContinuousMultilinearMap.mkPiAlgebraFin_apply,List.ofFn_const,List.prod_replicate]

lemma apply_analytic (hc : ∀ n, ‖c n‖ ≤ 1)
    {p : A × A} (hp : ‖p.2‖ < 2) :
    AnalyticAt ℂ (fun q : A × A => (-2:ℂ) • (operators c).sum ((-1/2:ℂ) • q.2) q.1) p := by
  have hs : AnalyticAt ℂ (fun q : A × A => (-1/2 : ℂ) • q.2) p :=
    analyticAt_snd.const_smul
  have hn : ‖(-1/2 : ℂ) • p.2‖ < 1 := by
    rw [norm_smul]
    norm_num
    linarith
  have ht := (analytic c hc hn).comp (f := fun q : A × A => (-1/2 : ℂ) • q.2) hs
  have hu := (analyticAt_fst (𝕜 := ℂ) (p := p)).prod ht
  exact ((ContinuousLinearMap.apply ℂ A).analyticAt_bilinear _ |>.comp hu).const_smul

#print axioms apply_analytic
end ArnoldGerms.Disk.Series
