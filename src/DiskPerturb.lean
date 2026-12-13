import DiskCoeff
import DiskV
import DiskSlice
import GermsFlow

/-! The monomial-flow perturbation as a path in the disk algebra.
Its displacement belongs to the closed subspace of the prescribed order.
A local inverse on an affine slice lifts the path continuously at zero. -/
noncomputable section
namespace ArnoldGerms.Disk
open Filter Topology Metric
variable {r : ℕ} {t z : ℂ}

theorem coeff_tay (F : D) (n : ℕ) :
    PowerSeries.coeff n (tay F.coe) = coeff n F :=
  tay_coeff (hasSeries F).hasFPowerSeriesAt n

private lemma uniform_base (r : ℕ) (t : ℂ) (hz : ‖z‖ ≤ 1) :
    dist (Flow.base r t z) 1 ≤ ‖(r:ℂ)*t‖ := by
  rw [dist_eq_norm,Flow.base,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private lemma base_slit (ht : ‖(r:ℂ)*t‖ < 1) (hz : ‖z‖ ≤ 1) :
    Flow.base r t z ∈ Complex.slitPlane := by
  have he := (uniform_base r t hz).trans_lt ht
  rw [dist_eq_norm] at he
  simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one he

private lemma flow_diff (ht : ‖(r:ℂ)*t‖ < 1) (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ (Flow.P r t) z := by
  have hc : DifferentiableAt ℂ (Flow.base r t) z := by unfold Flow.base; fun_prop
  exact differentiableAt_id.mul (hc.cpow (differentiableAt_const (-(r:ℂ)⁻¹)) (base_slit ht hz))

def perturbation (r : ℕ) (t : ℂ) : D :=
  if ht : ‖(r:ℂ)*t‖ < 1 then
    mk (Flow.P r t)
      (fun z hz => (flow_diff ht (show ‖z‖ ≤ 1 by simpa [mem_closedBall] using hz)).continuousAt.continuousWithinAt)
      (fun z hz => (flow_diff ht (show ‖z‖ ≤ 1 by simpa [mem_closedBall] using ball_subset_closedBall hz)).differentiableWithinAt)
  else Z

theorem perturbation_apply (ht : ‖(r:ℂ)*t‖ < 1) (hz : ‖z‖ ≤ 1) :
    (perturbation r t).coe z = Flow.P r t z := by
  rw [perturbation,dif_pos ht]
  exact coe_mk _ _ _ hz

theorem perturbation_zero (r : ℕ) : perturbation r 0 = Z := by
  apply ext
  intro z hz
  rw [perturbation_apply (r:=r) (t:=0) (by simp) hz,coe_Z hz]
  simp [Flow.P,Flow.unitFactor,Flow.base]

theorem perturbation_mem (hr : r ≠ 0) (t : ℂ) : perturbation r t - Z ∈ V r := by
  by_cases ht : ‖(r:ℂ)*t‖ < 1
  · rw [mem_V_iff,Asymptotics.isBigO_iff]
    refine ⟨‖t‖ + 1, ?_⟩
    have hh := (Flow.leading_correction hr t).norm.eventually
      (gt_mem_nhds (show ‖t‖ < ‖t‖ + 1 by linarith))
    filter_upwards [eventually_nhdsWithin_iff.mp hh,closedBall_mem_nhds (0:ℂ) zero_lt_one] with x hx hx'
    have hz : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx'
    rw [coe_sub, perturbation_apply ht hz,coe_Z hz]
    by_cases h : x = 0
    · simp [h,Flow.P]
    · have h' : ‖(Flow.P r t x - x) / x^(r+1)‖ < ‖t‖ + 1 := hx h
      rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr (pow_ne_zero _ h))] at h'
      exact h'.le
  · rw [perturbation,dif_neg ht,sub_self]
    exact (V r).zero_mem

theorem perturbation_tendsto (r : ℕ) : Tendsto (perturbation r) (𝓝 0) (𝓝 Z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : ContinuousAt (fun x : ℂ => x ^ (-(r:ℂ)⁻¹)) 1 :=
    continuousAt_id.cpow continuousAt_const Complex.one_mem_slitPlane
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  have hc' : ContinuousAt (fun u : ℂ => ‖(r:ℂ)*u‖) 0 := by fun_prop
  have hh : ∀ᶠ u : ℂ in 𝓝 0, ‖(r:ℂ)*u‖ < min δ 1 :=
    hc'.eventually_lt continuousAt_const (by simpa using lt_min hδ zero_lt_one)
  filter_upwards [hh] with t ht
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (norm_le_iff _ (half_pos hε).le).mpr
  intro z hz
  have hu : ‖Flow.unitFactor r t z - 1‖ < ε/2 := by
    simpa only [dist_eq_norm,Complex.one_cpow,Flow.unitFactor] using
      he ((uniform_base r t hz).trans_lt h₁)
  rw [coe_sub,perturbation_apply h₂ hz,coe_Z hz,Flow.P,
      show z*Flow.unitFactor r t z - z = z*(Flow.unitFactor r t z-1) by ring,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hu.le

theorem solve_perturbation {F : D → D} {x : D} (hr : r ≠ 0)
    (hx : F x = Z) (hi : SliceInverse F x (V r)) :
    ∃ G : ℂ → D, Tendsto G (𝓝 0) (𝓝 x) ∧ (∀ t, G t - x ∈ V r) ∧
      ∀ᶠ t : ℂ in 𝓝 0, F (G t) = perturbation r t := by
  obtain ⟨e,he,he'⟩ := hi
  have ez : e 0 = 0 := by
    apply Subtype.ext
    have hz := he' 0 he
    simpa only [Submodule.coe_zero,add_zero,left_eq_add] using hz
  have et : (0 : V r) ∈ e.target := ez ▸ e.map_source he
  have es : e.symm 0 = 0 := by simpa only [ez] using e.left_inv he
  let Y : ℂ → V r := fun t => ⟨_,perturbation_mem hr t⟩
  have hy : Tendsto Y (𝓝 0) (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    simpa only [Y, Submodule.coe_zero, sub_self] using
      (perturbation_tendsto r).sub (tendsto_const_nhds (x:=Z) (f:=𝓝 (0:ℂ)))
  refine ⟨fun t => x + (e.symm (Y t) : D), ?_, fun t => ?_, ?_⟩
  · have hs : Tendsto (fun t => (e.symm (Y t) : D)) (𝓝 0) (𝓝 0) := by
      have hh := (e.continuousAt_symm et).tendsto.comp hy
      rw [es] at hh
      exact tendsto_subtype_rng.mp hh
    simpa only [add_zero] using (tendsto_const_nhds (x:=x)).add hs
  · rw [add_sub_cancel_left]
    exact (e.symm (Y t)).property
  · filter_upwards [hy (e.open_target.mem_nhds et)] with t ht
    rw [he' _ (e.map_target ht), e.right_inv ht, hx]
    exact add_sub_cancel _ _

#print axioms perturbation_mem
#print axioms perturbation_tendsto
#print axioms solve_perturbation
end ArnoldGerms.Disk
