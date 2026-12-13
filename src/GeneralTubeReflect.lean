import GeneralTubeBase

/-! Reflection exchanging the axial coordinate with an arbitrary unit linear form. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {d : ℕ}


def axisReflection (a : ℝ) (b : Transverse d) :
    (ℝ × Transverse d) →ₗ[ℝ] (ℝ × Transverse d) where
  toFun w := (a*w.1 + ⟪b,w.2⟫, w.2 + ((w.1-(a*w.1+⟪b,w.2⟫))/(1-a)) • b)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, Prod.mk_add_mk]
    apply Prod.ext
    · simp only; ring
    · simp only
      rw [show (x.1+y.1 - (a*(x.1+y.1) + (⟪b,x.2⟫+⟪b,y.2⟫)))/(1-a) =
        (x.1-(a*x.1+⟪b,x.2⟫))/(1-a) + (y.1-(a*y.1+⟪b,y.2⟫))/(1-a) by ring, add_smul]
      abel
  map_smul' c x := by
    apply Prod.ext
    · simp [real_inner_smul_right]; ring
    · simp [real_inner_smul_right, smul_add, smul_smul]
      congr 2
      ring

private lemma axis_identity (a : ℝ) (b : Transverse d) (hu : a^2+‖b‖^2=1)
    (x : ℝ) (y : Transverse d) :
    ((x-(a*x+⟪b,y⟫))/(1-a))*(1-a) = x-(a*x+⟪b,y⟫) := by
  by_cases ha : a = 1
  · subst a
    have hb : b = 0 := norm_eq_zero.mp (by nlinarith)
    simp [hb]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm ha))

lemma reflect_first (a : ℝ) (b : Transverse d) (hu : a^2+‖b‖^2=1)
    (x : ℝ) (y : Transverse d) :
    a*(a*x+⟪b,y⟫) + ⟪b, y + ((x-(a*x+⟪b,y⟫))/(1-a)) • b⟫ = x := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linear_combination ((x-(a*x+⟪b,y⟫))/(1-a))*hu + (1+a)*axis_identity a b hu x y

private lemma axis_involutive (a : ℝ) (b : Transverse d) (hu : a^2+‖b‖^2=1) :
    Function.Involutive (axisReflection a b) := by
  rintro ⟨x,y⟩
  let f (z : ℝ × Transverse d) :=
    (a*z.1+⟪b,z.2⟫, z.2 + ((z.1-(a*z.1+⟪b,z.2⟫))/(1-a)) • b)
  change f (f (x,y)) = (x,y)
  simp only [f, reflect_first a b hu x y]
  rw [add_assoc, ← add_smul, ← add_div, sub_add_sub_cancel, sub_self, zero_div,
    zero_smul, add_zero]

private lemma polar_square (a x y s h : ℝ) (hu : a^2+h=1)
    (hh : s*(1-a) = x-(a*x+y)) :
    (a*x+y)^2 + (2*(s*y)+s^2*h) = x^2 := by
  have he : y = x-a*x-s*(1-a) := by linarith
  rw [he]
  linear_combination s^2*hu

lemma reflect_square (a : ℝ) (b : Transverse d) (hu : a^2+‖b‖^2=1)
    (x : ℝ) (y : Transverse d) :
    (a*x+⟪b,y⟫)^2 + ‖y + ((x-(a*x+⟪b,y⟫))/(1-a)) • b‖^2 = x^2 + ‖y‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm b y, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination polar_square a x ⟪b,y⟫ _ _ hu (axis_identity a b hu x y)

local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × Transverse d)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (Transverse d))

theorem axisReflection_apply (a : ℝ) (b : Transverse d) (w : ℝ × Transverse d) :
    axisReflection a b w = (a*w.1 + ⟪b,w.2⟫,
      w.2 + ((w.1-(a*w.1+⟪b,w.2⟫))/(1-a)) • b) := rfl

/-- The reflection is its own inverse, so its determinant has absolute value one. -/
theorem axisReflection_measure (a : ℝ) (b : Transverse d) (hu : a^2+‖b‖^2=1) :
    MeasurePreserving (axisReflection a b) volume volume ∧ MeasurableEmbedding (axisReflection a b) := by
  let L := axisReflection a b
  have hL : Function.Involutive L := axis_involutive a b hu
  have hsq : L ^ 2 = 1 := by rw [sq]; exact LinearMap.ext (fun x => hL x)
  have hdet : (LinearMap.det L) ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
  have hne : LinearMap.det L ≠ 0 := by intro h; simp [h] at hdet
  have hm := L.continuous_of_finiteDimensional.measurable
  have hp : MeasurePreserving L volume volume := by
    refine ⟨hm, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne]
    rcases sq_eq_one_iff.mp hdet with h|h <;> simp [h]
  let e : (ℝ × Transverse d) ≃ᵐ (ℝ × Transverse d) := {
    toFun := L
    invFun := L
    left_inv := hL
    right_inv := hL
    measurable_toFun := hm
    measurable_invFun := hm
  }
  exact ⟨hp,e.measurableEmbedding⟩

theorem integral_reflectD (a : ℝ) (b : Transverse d) (hu : a^2+‖b‖^2=1)
    (g : ℝ × Transverse d → ℝ) :
    (∫ x, g x) = ∫ w : ℝ × Transverse d, g
      (a*w.1 + ⟪b,w.2⟫, w.2 + ((w.1-(a*w.1+⟪b,w.2⟫))/(1-a)) • b) := by
  obtain ⟨hp,he⟩ := axisReflection_measure a b hu
  exact (hp.integral_comp he g).symm

#print axioms integral_reflectD
end Arnold1987
