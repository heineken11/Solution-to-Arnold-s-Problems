import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
/-! Integrating analytic functions precomposed by continuous families of
linear contractions. The coefficients are Bochner integrals of multilinear maps. -/
noncomputable section
namespace ArnoldGerms.Higher
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 600000 in
theorem average {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : ℝ → E →L[ℂ] E) (hc : Continuous L) (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖L t‖ ≤ 1)
    {f : E → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun x => ∫ t in (0:ℝ)..1, f (L t x)) 0 := by
  obtain ⟨p,r,hp⟩ := hf
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  haveI : IsFiniteMeasure μ := by unfold μ; infer_instance
  have ht : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => Ioc_subset_Icc_self h)
  let A (n : ℕ) (t : ℝ) := p.compContinuousLinearMap (L t) n
  have ha (n : ℕ) : Continuous (A n) :=
    ((p n).compContinuousLinearMapLRight (E:=fun _ => E)).cont.comp
      (continuous_pi (fun _ => hc))
  have hnorm (n : ℕ) : ∀ᵐ t ∂μ, ‖A n t‖ ≤ ‖p n‖ := by
    filter_upwards [ht] with t t'
    exact (p.norm_compContinuousLinearMap_le (L t) n).trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hb _ t')))
  let q : FormalMultilinearSeries ℂ E ℂ := fun n => ∫ t, A n t ∂μ
  have hq : p.radius ≤ q.radius := by
    apply FormalMultilinearSeries.radius_le_of_le
    intro n
    exact (norm_integral_le_of_norm_le_const (hnorm n)).trans (by simp [μ,Measure.real])
  refine ⟨q,r,hp.r_le.trans hq,hp.r_pos,?_⟩
  intro y hy
  rw [EMetric.mem_ball,edist_zero_right,enorm_eq_nnnorm] at hy
  have hsum : Summable (fun n => ‖p n‖ * ‖y‖^n) :=
    p.summable_norm_mul_pow (r:=‖y‖₊) (hy.trans_le hp.r_le)
  have hsum' := hasSum_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n t => A n t (fun _ => y)) (f:=fun t => f (L t y))
    (fun n _ => ‖p n‖ * ‖y‖^n)
    (fun n => ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ
      (fun _ => y)).continuous.comp (ha n)).aestronglyMeasurable)
    (fun n => (hnorm n).mono (fun t ht' => ((A n t).le_opNorm (fun _ => y)).trans
      (by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; gcongr)))
    (Eventually.of_forall (fun _ => hsum)) (integrable_const _) (by
      filter_upwards [ht] with t h
      have hn : ‖L t y‖ ≤ ‖y‖ := ((L t).le_opNorm y).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hb _ h))
      have hmem : L t y ∈ EMetric.ball (0:E) r := by
        rw [EMetric.mem_ball,edist_zero_right,enorm_eq_nnnorm]
        exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (show ‖L t y‖₊ ≤ ‖y‖₊ from hn)) hy
      have hs := hp.hasSum hmem
      rw [zero_add] at hs
      exact hs)
  rw [zero_add,intervalIntegral.integral_of_le zero_le_one]
  have he (n : ℕ) : q n (fun _ => y) = ∫ t, A n t (fun _ => y) ∂μ :=
    ContinuousMultilinearMap.integral_apply (φ:=A n) (ha n).integrableOn_Ioc _
  simp_rw [he]
  exact hsum'
#print axioms average
end ArnoldGerms.Higher
