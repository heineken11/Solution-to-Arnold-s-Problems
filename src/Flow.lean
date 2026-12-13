import FlowSmooth
import FlowPeriods
import Mathlib.Topology.Order.IntermediateValue

/-! # Arnold 1996–21

No continuous injection reverses this entire flow. The key distinction is that
the reflection conjugating each rational sample to its inverse may depend on
the sample time. The real vector space ℝ × ℂ models ℝ³.
-/
noncomputable section
namespace Arnold1996
open Filter
open scoped Real Topology ContDiff

theorem axis_endpoint_bound {H : ℝ × ℂ → ℝ × ℂ} (hcont : Continuous H)
    (hinj : Function.Injective H) (hr : ReversesFlow H)
    {x : ℝ} (hx : x = 1/2 ∨ x = -(1/2)) :
    |(H (x,0)).1| ≤ 1/2 := by
  let f : ℂ → ℝ := fun z => |(H (x,z)).1|
  have hc : Continuous f :=
    (hcont.comp (continuous_const.prodMk continuous_id)).fst.abs
  apply le_of_tendsto (show Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (f 0)) from hc.continuousWithinAt)
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  have hp := periodTwo_plane (periodTwo_map hinj hr (plane_periodTwo hx (z := z) hz))
  change |(H (x,z)).1| ≤ 1/2
  rcases hp with h | h <;> rw [h] <;> norm_num

theorem axis_centre_bound {H : ℝ × ℂ → ℝ × ℂ} (hcont : Continuous H)
    (hinj : Function.Injective H) (hr : ReversesFlow H) :
    |(H (0,0)).1| ≤ 1/2 := by
  let h : ℝ → ℝ := fun x => (H (x,0)).1
  have hc : Continuous h := (hcont.comp (continuous_id.prodMk continuous_const)).fst
  have hi : Function.Injective h := by
    intro x y he
    have hh : H (x,0) = H (y,0) :=
      Prod.ext he ((preserves_axis hinj hr x).trans (preserves_axis hinj hr y).symm)
    exact congrArg Prod.fst (hinj hh)
  have hl : |h (-(1/2))| ≤ 1/2 := axis_endpoint_bound hcont hinj hr (Or.inr rfl)
  have hu : |h (1/2)| ≤ 1/2 := axis_endpoint_bound hcont hinj hr (Or.inl rfl)
  rw [abs_le] at hl hu
  change |h 0| ≤ 1/2
  rw [abs_le]
  have h₁ : -(1/2 : ℝ) ≤ 0 := by norm_num
  have h₂ : (0 : ℝ) ≤ 1/2 := by norm_num
  rcases hc.strictMono_of_inj hi with hm | hm
  · exact ⟨hl.1.trans (hm.monotone h₁), (hm.monotone h₂).trans hu.2⟩
  · exact ⟨hu.1.trans (hm.antitone h₂), (hm.antitone h₁).trans hl.2⟩

theorem central_limit :
    Tendsto (fun t => phi t (0,1)) atTop (𝓝 (0,0)) := by
  have hs : Tendsto (fun t => (phi t (0,1)).2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [phi_norm, mul_zero, Real.cos_zero, mul_neg, mul_one, norm_one]
      using Real.tendsto_exp_neg_atTop_nhds_zero
  exact tendsto_const_nhds.prodMk_nhds hs

theorem backward_norm {p : ℝ × ℂ} (hx : |p.1| ≤ 1/2) {t : ℝ} (ht : 0 ≤ t) :
    ‖p.2‖ ≤ ‖(phi (-t) p).2‖ := by
  rw [abs_le] at hx
  have hc : 0 ≤ Real.cos (π*p.1) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [mul_le_mul_of_nonneg_left hx.1 Real.pi_pos.le])
      (by linarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le])
  rw [phi_norm, neg_mul_neg]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (mul_nonneg ht hc))

/-- The irreversibility obstruction needs only continuity and injectivity. -/
theorem no_continuous_reverser (H : ℝ × ℂ → ℝ × ℂ) (hcont : Continuous H)
    (hinj : Function.Injective H) : ¬ ReversesFlow H := by
  intro hr
  have ht : Tendsto (fun t => phi (-t) (H (0,1))) atTop (𝓝 (H (0,0))) := by
    apply (hcont.continuousAt.tendsto.comp central_limit).congr
    exact fun t => hr t (0,1)
  have he : (H (0,1)).1 = (H (0,0)).1 :=
    tendsto_nhds_unique tendsto_const_nhds ht.fst_nhds
  have hb : |(H (0,1)).1| ≤ 1/2 := by rw [he]; exact axis_centre_bound hcont hinj hr
  have hn : ‖(H (0,1)).2‖ ≤ ‖(H (0,0)).2‖ := by
    apply ge_of_tendsto ht.snd_nhds.norm
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t h
    exact backward_norm hb h
  have hz : (H (0,0)).2 = 0 := preserves_axis hinj hr 0
  rw [hz, norm_zero] at hn
  have heq : H (0,1) = H (0,0) :=
    Prod.ext he ((norm_le_zero_iff.mp hn).trans hz.symm)
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg Prod.snd (hinj heq))

theorem no_homeomorphic_reverser (H : (ℝ × ℂ) ≃ₜ (ℝ × ℂ)) : ¬ ReversesFlow H :=
  no_continuous_reverser H H.continuous H.injective

/-- Both existence questions are answered by the same explicit field and flow. -/
theorem arnold_1996_21 :
    (∀ p, AnalyticAt ℝ field p) ∧ ContDiff ℝ ∞ field ∧
    (∀ p, AnalyticAt ℝ (fun q : ℝ × ℝ × ℂ => phi q.1 q.2) p) ∧
    (∀ p, phi 0 p = p) ∧
    (∀ s t p, phi (s+t) p = phi s (phi t p)) ∧
    (∀ p t, HasDerivAt (fun s => phi s p) (field (phi t p)) t) ∧
    HasReverser 1 ∧
    (∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ HasReverser t) ∧
    (∀ H : (ℝ × ℂ) ≃ₜ (ℝ × ℂ), ¬ ReversesFlow H) :=
  ⟨field_analytic, field_smooth, flow_analytic, phi_zero, phi_add, solves_field,
    reversible_one, reversible_small, no_homeomorphic_reverser⟩

#print axioms arnold_1996_21

end Arnold1996
