import HyperbolicAll

/-! Explicit, distinct lifts of the two null lines of the Cartesian Hessian. -/
noncomputable section
namespace ArnoldHyper
open Real

/-- All solutions in angular coordinates are the two lines modulo π.
The strict gap separates them, and both accumulate the same rotation in
one circuit around the origin. -/
theorem both_null_lines {D : ℝ} (f : Space D) :
    ∃ α β : ℝ → ℝ, Continuous α ∧ Continuous β ∧
      (∀ x, 0 < α x - β x ∧ α x - β x < π) ∧
      (∀ x, α (x+2*π) = α x + crossIndex D f.fn * (2*π)) ∧
      (∀ x, β (x+2*π) = β x + crossIndex D f.fn * (2*π)) ∧
      ∀ x θ : ℝ, fderiv ℝ (fderiv ℝ (cartesian D f.fn)) (Complex.exp (↑x * Complex.I))
        (Complex.exp (↑θ * Complex.I)) (Complex.exp (↑θ * Complex.I)) = 0 ↔
          (∃ k : ℤ, θ = α x + k*π) ∨ ∃ k : ℤ, θ = β x + k*π := by
  obtain ⟨γ,w,h⟩ := angle_data f.hyp
  let δ x := Real.arccos (w x)
  have hc : Continuous δ := Real.continuous_arccos.comp h.offset
  have he (x : ℝ) : Real.cos (δ x) = w x :=
    Real.cos_arccos (abs_lt.mp (h.bound x)).1.le (abs_lt.mp (h.bound x)).2.le
  have hp (x : ℝ) : δ (x+2*π) = δ x := by unfold δ; rw [h.per]
  have hi : 2 * (crossIndex D f.fn * (2*π)) = 4*π - turn D f.fn := by
    unfold crossIndex
    field_simp
    ring
  refine ⟨fun x => (γ x + δ x)/2,fun x => (γ x - δ x)/2,
    (h.cont.add hc).div_const _,(h.cont.sub hc).div_const _,?_,?_,?_,?_⟩
  · intro x
    rw [show (γ x + δ x)/2 - (γ x - δ x)/2 = δ x by ring]
    refine ⟨Real.arccos_pos.mpr (abs_lt.mp (h.bound x)).2,(Real.arccos_le_pi _).lt_of_ne ?_⟩
    intro hπ
    have hh := he x
    rw [show δ x = π from hπ,Real.cos_pi] at hh
    exact (abs_lt.mp (h.bound x)).1.ne hh
  · intro x
    dsimp only
    rw [h.step, hp]
    linarith
  · intro x
    dsimp only
    rw [h.step, hp]
    linarith
  · intro x θ
    rw [directional_Hessian f.hyp.sm f.hyp.per]
    change nullQ D f.fn x θ = 0 ↔ _
    rw [h.null, ← he, eq_comm, Real.cos_eq_cos_iff]
    constructor
    · rintro ⟨k,hk|hk⟩
      · exact Or.inl ⟨k,by linarith⟩
      · exact Or.inr ⟨k,by linarith⟩
    · rintro (⟨k,hk⟩|⟨k,hk⟩)
      · exact ⟨k,Or.inl (by linarith)⟩
      · exact ⟨k,Or.inr (by linarith)⟩

#print axioms both_null_lines
end ArnoldHyper


