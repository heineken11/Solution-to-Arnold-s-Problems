import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniqueness from a real open patch in several complex variables

For each nearby y, restrict the holomorphic function to the complex line
Re y + t Im y. Compactness keeps the line in the original domain for |t| ≤ 2.
The one-variable identity theorem gives vanishing at t = i. -/
noncomputable section
namespace Arnold1987.AllDims
open Set Filter Topology Metric
variable {ι : Type} [Fintype ι]

def complexify (x : ι → ℝ) : ι → ℂ := fun i => x i

private def vary (y : ι → ℂ) (z : ℂ) : ι → ℂ :=
  fun i => (y i).re + z * (y i).im

omit [Fintype ι] in
private theorem vary_cont : Continuous (fun p : (ι → ℂ) × ℂ => vary p.1 p.2) := by
  apply continuous_pi
  intro i
  unfold vary
  fun_prop

private theorem line_vanish {F : (ι → ℂ) → ℂ} {U : Set (ι → ℂ)}
    (hf : AnalyticOnNhd ℂ F U) (y : ι → ℂ)
    (hy : ∀ z ∈ closedBall (0:ℂ) 2, vary y z ∈ U)
    (he : ∀ᶠ u in 𝓝 (fun i => (y i).re), F (complexify u) = 0) : F y = 0 := by
  have hp : AnalyticOnNhd ℂ (F ∘ vary y) (closedBall (0:ℂ) 2) := by
    intro z hz
    refine (hf _ (hy _ hz)).comp (f:=vary y) ?_
    apply analyticAt_pi_iff.mpr
    intro i
    exact analyticAt_const.add (analyticAt_id.fun_mul analyticAt_const)
  have hc : Continuous (fun t : ℝ => fun i => (y i).re + t * (y i).im) := by
    apply continuous_pi; intro i; fun_prop
  have h0 : Tendsto (fun t : ℝ => fun i => (y i).re + t * (y i).im)
      (𝓝[≠] (0:ℝ)) (𝓝 (fun i => (y i).re)) := by
    simpa using (hc.continuousWithinAt (x:=(0:ℝ)) (s:={(0:ℝ)}ᶜ)).tendsto
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x:=(0:ℝ)) (s:={(0:ℝ)}ᶜ)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℂ), (F ∘ vary y) z = 0 := by
    intro h
    obtain ⟨t,ht,ht'⟩ := ((ht.eventually h).and (h0.eventually he)).exists
    apply ht
    dsimp only [Function.comp_apply]
    have eq : vary y (t:ℂ) = complexify (fun i => (y i).re + t * (y i).im) := by
      funext i; simp [vary,complexify]
    rw [eq]; exact ht'
  have hi := hp.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_closedBall (0:ℂ) 2).isPreconnected (mem_closedBall_self (by norm_num)) hfreq
    (show Complex.I ∈ closedBall (0:ℂ) 2 by norm_num)
  have hi' : vary y Complex.I = y := by
    funext i; simp [vary, mul_comm Complex.I, Complex.re_add_im]
  change F (vary y Complex.I) = 0 at hi
  rwa [hi'] at hi

theorem complex_zero_of_real_patch {F : (ι → ℂ) → ℂ} {U : Set (ι → ℂ)}
    (ho : IsOpen U) (hu : IsPreconnected U) (hf : AnalyticOnNhd ℂ F U)
    (x : ι → ℝ) (hx : complexify x ∈ U)
    (he : ∀ᶠ u in 𝓝 x, F (complexify u) = 0) : EqOn F 0 U := by
  apply hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hu hx
  have hh : {complexify x} ×ˢ closedBall (0:ℂ) 2 ⊆
      (fun p : (ι → ℂ) × ℂ => vary p.1 p.2) ⁻¹' U := by
    rintro ⟨y,z⟩ ⟨hy,_⟩
    have hz : y = complexify x := hy
    subst y
    have eq : vary (complexify x) z = complexify x := by funext i; simp [vary,complexify]
    simpa only [mem_preimage,eq] using hx
  obtain ⟨V,W,hV,_,hv,hw,hvw⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall (0:ℂ) 2) (ho.preimage vary_cont) hh
  have hc : Continuous (fun y : ι → ℂ => fun i => (y i).re) := by
    apply continuous_pi; intro i; fun_prop
  have ht : Tendsto (fun y : ι → ℂ => fun i => (y i).re) (𝓝 (complexify x)) (𝓝 x) := by
    simpa [complexify] using hc.continuousAt (x:=complexify x) |>.tendsto
  filter_upwards [hV.mem_nhds (hv (mem_singleton _)),
    ht.eventually (eventually_eventually_nhds.mpr he)] with y hy hey
  exact line_vanish hf y (fun z hz => hvw (show (y,z) ∈ V ×ˢ W from ⟨hy,hw hz⟩)) hey

#print axioms complex_zero_of_real_patch
end Arnold1987.AllDims
