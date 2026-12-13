import GeneralTubeRaw
import GeneralTubeVolume

/-! Compact spherical tubes in every odd dimension from five onward. -/
noncomputable section
namespace Arnold1987.Higher
open MvPolynomial

/-- All 2d transverse coordinates enter the polynomial separately.
The exceptional direction p=q=r=0 is included. -/
theorem tube_all_odd (d : ℕ) (hd : 0 < d) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ∃ Q : RawD d, Q ≠ 0 ∧ ∀ (p q r : ℝ) (b : Transverse d) (c : ℝ),
      0 < p^2+q^2+r^2+‖b‖^2 →
      eval (vec p q r b c (cutVolumeD d e p q r b c)) Q = 0 ∧
      eval (vec p q r b c (upperVolumeD d e p q r b c)) Q = 0 := by
  obtain ⟨Q,hQ,h⟩ := joint d (unitBallD d) e
  refine ⟨Q,hQ,?_⟩
  intro p q r b c hw
  constructor
  · exact h p q r b c _ hw (fun ha => Or.inl (volume_reductionD hd he he1 p q r b c hw ha))
  · apply h p q r b c _ hw
    intro ha
    right
    rw [upper_reductionD hd he he1 p q r b c hw ha,neg_div]
    rfl

#print axioms tube_all_odd
end Arnold1987.Higher
