import IterDefs

/-! Compactness and absolute integrability for lifted weighted moments. -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory Set
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem lift_compact (h : ℕ) (R : ℝ) {K : Set (ℝ × E)} (hk : IsCompact K) :
    IsCompact (lift h R K) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨L,hL⟩ := hk.isBounded.exists_norm_le
  apply compact_of_box (L + |R|)
  · exact hk.isClosed.preimage
      (show Continuous (fun w : Axis (h+1) × E =>
        (RadialEven.rad w.1.1 w.1.2 - R, w.2)) by unfold RadialEven.rad; fun_prop)
  intro w hw
  have hb := hL (RadialEven.rad w.1.1 w.1.2 - R, w.2) hw
  rw [Prod.norm_def, Real.norm_eq_abs] at hb
  obtain ⟨hv,hy⟩ := max_le_iff.mp hb
  have hr := (abs_le.mp hv).2
  rw [Prod.norm_def]
  refine max_le (radial_norm_bound w.1 _ (by linarith [norm_nonneg w.2,abs_nonneg R]) ?_)
    (by linarith [abs_nonneg R])
  unfold RadialEven.rad at hr
  linarith [le_abs_self R]

variable [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]

theorem moment_integrable {D : Set E} (hc : IsCompact D) (B : E →ₗ[ℝ] ℝ)
    (t : ℝ) {w : E → ℝ} (hw : Continuous w) :
    Integrable (fun z => if z ∈ D ∧ B z ≤ t then w z else 0) := by
  have hk : IsCompact (D ∩ {z | B z ≤ t}) :=
    hc.inter_right (isClosed_le B.continuous_of_finiteDimensional continuous_const)
  convert (hw.continuousOn.integrableOn_compact (μ:=volume) hk).integrable_indicator hk.measurableSet using 1
  ext z; simp [Set.indicator]

#print axioms lift_compact
#print axioms moment_integrable
end Arnold1987.Iter
