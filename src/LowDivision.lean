import LowDegree
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Smooth division at common simple roots -/
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {F G : ℝ → ℝ}

def secant (F : ℝ → ℝ) (a : ℝ) (n : ℕ) (x : ℝ) :=
  ∫ t : ℝ in 0..1, t^n * deriv^[n+1] F (a+t*(x-a))

theorem secant_step (hf : ContDiff ℝ ∞ F) (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (secant F a n) (secant F a (n+1) x) x := by
  let f (k : ℕ) (y t : ℝ) := t^k * deriv^[k+1] F (a+t*(y-a))
  have hc (k : ℕ) : Continuous (uncurry (f k)) := by
    have hh := (hf.iterate_deriv (k+1)).continuous
    unfold f uncurry
    fun_prop
  have ht (k : ℕ) (y : ℝ) : Continuous (f k y) :=
    (hc k).comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := x-1) (b:=x+1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).bddAbove_image (hc (n+1)).norm.continuousOn
  have hb : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 1), ∀ y ∈ Metric.ball x 1, ‖f (n+1) y t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    exact hC ⟨(y,t),⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,ht'.1.le,ht'.2⟩,rfl⟩
  have hd (t y : ℝ) : HasDerivAt (fun z => f n z t) (f (n+1) y t) y := by
    have hh := (diff (hf.iterate_deriv (n+1)) _).comp y
      ((((hasDerivAt_id' y).sub_const a).const_mul t).const_add a)
    unfold f
    convert hh.const_mul (t^n) using 1
    rw [iterate_succ_apply' deriv (n+1), pow_succ]
    ring
  unfold secant
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=f n) (F':=f (n+1)) (bound:=fun _ => C) (μ:=volume.restrict (Ioc 0 1)) one_pos
    (Eventually.of_forall fun y => (ht n y).aestronglyMeasurable)
    (ht n x).integrableOn_Ioc (ht (n+1) x).aestronglyMeasurable hb
    (integrableOn_const measure_Ioc_lt_top.ne)
    (Eventually.of_forall fun t y _ => hd t y)).2

theorem secant_smooth (hf : ContDiff ℝ ∞ F) (a : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (secant F a n) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing n with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (secant_step hf a n x).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (secant_step hf a n x).differentiableAt, by simp, ?_⟩
    rw [show deriv (secant F a n) = secant F a (n+1) from
      funext fun x => (secant_step hf a n x).deriv]
    exact ih _

theorem secant_self (F : ℝ → ℝ) (a : ℝ) : secant F a 0 a = deriv F a := by
  simp [secant]

theorem secant_mul (hf : ContDiff ℝ ∞ F) (a x : ℝ) :
    (x-a) * secant F a 0 x = F x - F a := by
  have hc := (hf.iterate_deriv 1).continuous
  have hh (t : ℝ) : HasDerivAt (fun u => F (a+u*(x-a)))
      ((x-a) * deriv F (a+t*(x-a))) t := by
    convert (diff hf _).comp t (((hasDerivAt_id' t).mul_const (x-a)).const_add a) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _ => hh t)
    ((show Continuous (fun t => (x-a) * deriv F (a+t*(x-a))) from
      continuous_const.mul (hc.comp (continuous_const.add
        (continuous_id.mul continuous_const)))).intervalIntegrable _ _)
  simp only [secant, pow_zero, one_mul, ← intervalIntegral.integral_const_mul]
  simpa only [one_mul, zero_mul, add_zero, add_sub_cancel] using h

def ratio (G F : ℝ → ℝ) (x : ℝ) :=
  if F x = 0 then deriv G x / deriv F x else G x / F x

theorem smooth_ratio (hf : Hyper D F) (hg : Hyper D G)
    (hz : ∀ x, F x = 0 ↔ G x = 0) : ContDiff ℝ ∞ (ratio G F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : F x = 0
  · have hnx : secant F x 0 x ≠ 0 := by rw [secant_self]; exact hf.simple hx
    have hs := (secant_smooth hf.sm x 0)
    apply ((secant_smooth hg.sm x 0).contDiffAt.div hs.contDiffAt hnx).congr_of_eventuallyEq
    filter_upwards [hs.continuous.continuousAt.eventually_ne hnx] with y hy
    by_cases h : y = x
    · simp [ratio, h, hx, secant_self]
    have hn : y-x ≠ 0 := sub_ne_zero.mpr h
    have hf' : F y = (y-x) * secant F x 0 y := by simpa [hx] using (secant_mul hf.sm x y).symm
    have hg' : G y = (y-x) * secant G x 0 y := by
      simpa [(hz x).mp hx] using (secant_mul hg.sm x y).symm
    rw [ratio, if_neg (show F y ≠ 0 by rw [hf']; exact mul_ne_zero hn hy), hf',hg',
      mul_div_mul_left _ _ hn]
  · apply (hg.sm.contDiffAt.div hf.sm.contDiffAt hx).congr_of_eventuallyEq
    filter_upwards [hf.sm.continuous.continuousAt.eventually_ne hx] with y hy
    exact if_neg hy

theorem ratio_nonzero (hf : Hyper D F) (hg : Hyper D G)
    (hz : ∀ x, F x = 0 ↔ G x = 0) (x : ℝ) : ratio G F x ≠ 0 := by
  unfold ratio
  split_ifs with h
  · exact div_ne_zero (hg.simple ((hz x).mp h)) (hf.simple h)
  · exact div_ne_zero (mt (hz x).mpr h) h

theorem ratio_periodic (hf : Hyper D F) (hg : Hyper D G) : Periodic (ratio G F) (2*π) := by
  intro x
  simp only [ratio,hf.per x,hg.per x,per_deriv hf.per x,per_deriv hg.per x]

#print axioms smooth_ratio
end ArnoldHyper
