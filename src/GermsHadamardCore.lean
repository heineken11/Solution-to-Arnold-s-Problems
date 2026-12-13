import GermsHigher
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Hadamard division in the transverse coordinates via the real segment
from (z,0) to (z,w) and the complex Fréchet derivative. -/
noncomputable section
namespace ArnoldGerms.Higher
open Filter Topology MeasureTheory Set
variable {n : ℕ}

def slide (n : ℕ) (t : ℝ) : Space n →L[ℂ] Space n :=
  ((ContinuousLinearMap.inl ℂ ℂ (Fin n → ℂ)).comp (ContinuousLinearMap.fst ℂ _ _)) +
  (t:ℂ) • ((ContinuousLinearMap.inr ℂ ℂ (Fin n → ℂ)).comp (ContinuousLinearMap.snd ℂ _ _))

theorem slide_cont (n : ℕ) : Continuous (slide n) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

theorem slide_apply (p : Space n) (t : ℝ) : slide n t p = (p.1,t • p.2) := by
  change (p.1, (0:Fin n → ℂ)) + (t:ℂ) • ((0:ℂ),p.2) = _
  rw [Complex.coe_smul]
  simp

theorem slide_bound (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖slide n t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [slide_apply,Prod.norm_def,one_mul,Prod.norm_def p]
  exact max_le_max le_rfl (by
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2)

def transverseUnit (i : Fin n) : Space n := (0,Pi.single i 1)

theorem transverse_sum (p : Space n) :
    (0,p.2) = ∑ i, p.2 i • transverseUnit i := by
  apply Prod.ext
  · simp [Prod.fst_sum,transverseUnit]
  · funext j
    simp [Prod.snd_sum,transverseUnit,Finset.sum_apply,Pi.single_apply]

theorem transverse_analytic {f : Space n → ℂ} {p : Space n}
    (hf : AnalyticAt ℂ f p) (x : Space n) :
    AnalyticAt ℂ (fun q => fderiv ℂ f q x) p :=
  ((ContinuousLinearMap.apply ℂ ℂ x).analyticAt _).comp hf.fderiv

theorem hadamard_sum {f : Space n → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ p in 𝓝 (0 : Space n), f p - f (p.1,0) =
      ∑ i, p.2 i * ∫ t : ℝ in 0..1, fderiv ℂ f (slide n t p) (transverseUnit i) := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (0:Space n) hε] with p hp
  have ha (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : AnalyticAt ℂ f (slide n t p) := by
    apply he
    rw [Metric.mem_ball,dist_zero_right] at hp
    rw [dist_zero_right]
    rw [uIcc_of_le zero_le_one] at ht
    exact lt_of_le_of_lt ((slide n t).le_of_opNorm_le (slide_bound n t ht) p) (by rwa [one_mul])
  let g (t : ℝ) := slide n t p
  have dg (t : ℝ) : HasDerivAt g (0,p.2) t := by
    have hh := (hasDerivAt_const t p.1).prodMk ((hasDerivAt_id' t).smul_const p.2)
    simpa only [g,slide_apply,one_smul] using hh
  have hc (x : Space n) :
      ContinuousOn (fun t => fderiv ℂ f (slide n t p) x) (uIcc (0:ℝ) 1) := by
    intro t ht
    exact (transverse_analytic (ha t ht) x).continuousAt.comp_continuousWithinAt (f := g)
      (dg t).continuousAt.continuousWithinAt
  have hd (t) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt (f ∘ g) (fderiv ℂ f (slide n t p) (0,p.2)) t :=
    (((ha t ht).differentiableAt.hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt t (dg t)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc (0,p.2)).intervalIntegrable
  have h0 : g 0 = (p.1,0) := by simp [g,slide_apply]
  have h1 : g 1 = p := by simp [g,slide_apply]
  rw [Function.comp_apply, Function.comp_apply,h1,h0] at ht
  rw [← ht]
  have hsum (t : ℝ) : fderiv ℂ f (slide n t p) (0,p.2) =
      ∑ i, p.2 i * fderiv ℂ f (slide n t p) (transverseUnit i) := by
    rw [transverse_sum p,map_sum]
    simp only [map_smul,smul_eq_mul]
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : IntervalIntegrable
      (fun t => p.2 i * fderiv ℂ f (slide n t p) (transverseUnit i)) volume 0 1 :=
    (continuousOn_const.mul (hc _)).intervalIntegrable
  simp_rw [hsum]
  rw [intervalIntegral.integral_finset_sum hi]
  simp only [intervalIntegral.integral_const_mul]

#print axioms hadamard_sum
end ArnoldGerms.Higher


