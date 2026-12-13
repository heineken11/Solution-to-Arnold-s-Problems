import IterStep
import IterRadial

/-! Compact support and order of integration for the cross-sectional integral. -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory Set
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]

private def slice (R : ℝ) (K : Set (ℝ × E)) (i n : ℕ) (a : ℝ) (B : E →ₗ[ℝ] ℝ)
    (t : ℝ) (U : E → ℝ) (x : (ℝ × E) × ℝ) : ℝ :=
  if x.1 ∈ K ∧ |x.2| ≤ R+x.1.1 ∧ a*x.2 + B x.1.2 ≤ t then
    (R+x.1.1) * (x.2^i * ((R+x.1.1)^2-x.2^2)^n) * U x.1.2 else 0

private lemma slice_integrable (R : ℝ) (K : Set (ℝ × E)) (hk : IsCompact K)
    (i n : ℕ) (a : ℝ) (B : E →ₗ[ℝ] ℝ) (t : ℝ) (U : E → ℝ) (hU : Continuous U) :
    Integrable (slice R K i n a B t U) := by
  obtain ⟨M,hM⟩ := hk.bddAbove_image (f := fun w => R+w.1) (by fun_prop)
  have hc : Continuous B := B.continuous_of_finiteDimensional
  let S := {x : (ℝ × E) × ℝ | x.1 ∈ K ∧ |x.2| ≤ R+x.1.1 ∧ a*x.2 + B x.1.2 ≤ t}
  have hS : IsCompact S := by
    refine (hk.prod (isCompact_Icc (a := -M) (b := M))).of_isClosed_subset ?_ ?_
    · exact (hk.isClosed.preimage continuous_fst).inter
        ((isClosed_le (f := fun x : (ℝ × E) × ℝ => |x.2|) (g := fun x => R+x.1.1)
          (by fun_prop) (by fun_prop)).inter
        (isClosed_le (f := fun x : (ℝ × E) × ℝ => a*x.2 + B x.1.2) (g := fun _ => t)
          (by fun_prop) continuous_const))
    · intro x hx
      exact ⟨hx.1,abs_le.mp (hx.2.1.trans (hM ⟨x.1,hx.1,rfl⟩))⟩
  let V := fun x : (ℝ × E) × ℝ => (R+x.1.1) * (x.2^i * ((R+x.1.1)^2-x.2^2)^n) * U x.1.2
  have hv : Continuous V := by unfold V; fun_prop
  have he : slice R K i n a B t U = S.indicator V := by
    funext x
    simp [slice,S,Set.indicator,V]
  rw [he]
  exact (hv.continuousOn.integrableOn_compact hS).integrable_indicator hS.measurableSet

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)] in
private lemma cross_reshape (R : ℝ) (K : Set (ℝ × E)) (i n : ℕ)
    (a : ℝ) (B : E →ₗ[ℝ] ℝ) (t : ℝ) (U : E → ℝ) :
    crossMoment R K i n a B t U =
      ∫ w : ℝ × E, ∫ v : ℝ, slice R K i n a B t U (w,v) := by
  unfold crossMoment
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ K
  · rw [if_pos hw, ← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with v
    simp only [slice,hw,true_and]
    split <;> simp
  · simp [slice,hw]

lemma cross_reorder (R : ℝ) (K : Set (ℝ × E)) (hk : IsCompact K)
    (i n : ℕ) (a : ℝ) (B : E →ₗ[ℝ] ℝ) (t : ℝ) (U : E → ℝ) (hU : Continuous U) :
    crossMoment R K i n a B t U =
      ∫ y : E, ∫ v : ℝ, ∫ s : ℝ,
        if (s,y) ∈ K ∧ |v| ≤ R+s ∧ a*v + B y ≤ t then
          (R+s) * (v^i * ((R+s)^2-v^2)^n) * U y else 0 := by
  let F := slice R K i n a B t U
  have hf : Integrable F (((volume : Measure ℝ).prod (volume : Measure E)).prod volume) :=
    slice_integrable R K hk i n a B t U hU
  have hp := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E)
    (volume : Measure ℝ)).symm _
  let G := fun z : ℝ × E × ℝ => F ((z.1,z.2.1),z.2.2)
  have hg : Integrable G ((volume : Measure ℝ).prod ((volume : Measure E).prod volume)) :=
    (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [cross_reshape, Measure.volume_eq_prod ℝ E, ← integral_prod F hf,
      ← hp.integral_comp' F]
  change (∫ z, G z ∂(volume : Measure ℝ).prod ((volume : Measure E).prod volume)) = _
  rw [integral_prod_symm G hg, integral_prod _ hg.integral_prod_right]
  rfl

end Arnold1987.Iter
