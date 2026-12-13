import TubeSlice
import TubeCap

/-! The exact five-dimensional cut volume and its joint polynomial relation. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set MvPolynomial

/-- The nonnegative norm of the last block of a unit normal. -/
def normalB (v : Input) : ℝ := Real.sqrt (v 3^2 + v 4^2) / Real.sqrt (eval v W)

lemma normal_unit (v : Input) (hw : 0 < eval v W) :
    normalA v ^ 2 + (-normalB v)^2 = 1 := by
  have h := (normalized_fits v hw).1
  have hW : eval v W = eval v U + v 3^2 + v 4^2 := by simp [W]
  rw [neg_sq, normalB, div_pow, Real.sq_sqrt hw.le, Real.sq_sqrt (by positivity)]
  field_simp
  linarith

def partialRot (e : ℝ) (v : Input) (w : D5) : ℝ :=
  if tubeFn w.1 w.2 ≤ e^2 ∧
    (v 0*w.1.1 + v 1*w.1.2.1 + v 2*w.1.2.2) + Real.sqrt (v 3^2+v 4^2)*w.2.1 ≤ v 5
    then 1 else 0

lemma partialRot_integrable {e : ℝ} (he : 0 < e) (v : Input) :
    Integrable (partialRot e v) := by
  apply ind_integrable (fun w : D5 => tubeFn w.1 w.2 ≤ e^2 ∧
    (v 0*w.1.1 + v 1*w.1.2.1 + v 2*w.1.2.2) + Real.sqrt (v 3^2+v 4^2)*w.2.1 ≤ v 5)
    (fun _ => 1) (1+e)
  · rw [Set.setOf_and]
    apply IsClosed.inter
    · unfold tubeFn sq3 sq2; exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
  · intro w hw
    rw [Prod.norm_def]
    exact max_le_iff.mpr (tube_bounds he hw.1)
  · exact continuous_const

lemma first_rotation (e : ℝ) (v : Input) (x : D3) :
    (∫ y : D2, (sectionSet e v).indicator (1 : D5 → ℝ) (x,y)) =
    ∫ y : D2, partialRot e v (x,y) := by
  let f (s l : ℝ) := if (Real.sqrt (sq3 x)-1)^2+s ≤ e^2 ∧
      (v 0*x.1 + v 1*x.2.1 + v 2*x.2.2) + l ≤ v 5 then (1:ℝ) else 0
  refine Eq.trans ?_ (rotate2 (v 3) (v 4) f)
  apply integral_congr_ae
  filter_upwards with y
  simp only [Set.indicator, sectionSet, mem_inter_iff, tube, mem_setOf_eq,
    tubeFn, normalDot, sq2, Pi.one_apply, f]

lemma second_rotation {e : ℝ} (v : Input) (hw : 0 < eval v W) (y : D2) :
    (∫ x : D3, partialRot e v (x,y)) =
    ∫ x : D3, fiber e (normalA v) (offset v + (-normalB v)*y.1) (sq2 y) x := by
  let f (s l : ℝ) := if (Real.sqrt s-1)^2+sq2 y ≤ e^2 ∧
      l + Real.sqrt (v 3^2+v 4^2)*y.1 ≤ v 5 then (1:ℝ) else 0
  refine (rotate3 (v 0) (v 1) (v 2) f).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  have hu : eval v U = v 0^2+v 1^2+v 2^2 := by simp [U]
  have hw' := Real.sqrt_pos.mpr hw
  have heq : Real.sqrt (v 0^2+v 1^2+v 2^2)*x.1 + Real.sqrt (v 3^2+v 4^2)*y.1 ≤ v 5 ↔
      normalA v*x.1 ≤ offset v + -normalB v*y.1 := by
    unfold normalA offset normalB
    rw [hu]
    field_simp
    constructor <;> intro hx <;> linarith
  simp only [fiber, f, sq3, heq]

lemma volume_to_fiber {e : ℝ} (he : 0 < e) (v : Input) (hw : 0 < eval v W) :
    cutVolume e v = ∫ y : D2, ∫ x : D3,
      fiber e (normalA v) (offset v + (-normalB v)*y.1) (sq2 y) x := by
  have h := section_compact he v
  have hi : Integrable ((sectionSet e v).indicator (1 : D5 → ℝ)) :=
    (continuous_const.continuousOn.integrableOn_compact h).integrable_indicator h.measurableSet
  calc
    _ = ∫ w : D5, (sectionSet e v).indicator (1 : D5 → ℝ) w :=
      (integral_indicator_one h.measurableSet).symm
    _ = ∫ x : D3, ∫ y : D2, (sectionSet e v).indicator (1 : D5 → ℝ) (x,y) :=
      integral_prod _ hi
    _ = ∫ x : D3, ∫ y : D2, partialRot e v (x,y) :=
      integral_congr_ae (Filter.Eventually.of_forall (first_rotation e v))
    _ = ∫ y : D2, ∫ x : D3, partialRot e v (x,y) :=
      (integral_prod (partialRot e v) (partialRot_integrable he v)).symm.trans
        (integral_prod_symm (partialRot e v) (partialRot_integrable he v))
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (second_rotation v hw))

theorem volume_reduction {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (v : Input) (hw : 0 < eval v W) (ha : 0 < normalA v) :
    cutVolume e v = reduced e (normalA v) (offset v) := by
  let a := normalA v
  let b := -normalB v
  let t := offset v
  have hu : a^2+b^2=1 := normal_unit v hw
  have hu' : (-a)^2+b^2=1 := by rwa [neg_sq]
  have h₁ := weight_integrable he a b t
  have h₂ := weight_integrable he (-a) b t
  let g (w : D3) := 2*Real.pi/a * (weight e a b t w - weight e (-a) b t w)
  have hg : Integrable g := (h₁.sub h₂).const_mul _
  calc
    _ = ∫ y : D2, ∫ x : D3, fiber e a (t+b*y.1) (sq2 y) x := volume_to_fiber he v hw
    _ = ∫ y : D2, ∫ w : ℝ, g (w,y) :=
      integral_congr_ae (Filter.Eventually.of_forall (fiber_to_weight he he1 ha b t))
    _ = ∫ w : D3, g w := (integral_prod_symm g hg).symm
    _ = reduced e a t := by
      unfold g reduced
      rw [integral_const_mul, integral_sub h₁ h₂, weight_cap he a b t hu,
        weight_cap he (-a) b t hu']
      ring

/-- A single nonzero polynomial in the raw coordinates and volume covers
all closed lower half-spaces, including tangencies and the degenerate x-block. -/
theorem tube_algebraic {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ∃ Q : Raw, Q ≠ 0 ∧ ∀ v : Input, 0 < eval v W →
      eval (withValue v (cutVolume e v)) Q = 0 := by
  obtain ⟨Q,hQ,h⟩ := cap_polynomial e
  refine ⟨Q,hQ,?_⟩
  intro v hw
  obtain ⟨hw', ha, ht⟩ := same_coefficients v (cutVolume e v)
  apply h _ (hw'.symm ▸ hw)
  rw [ha,ht]
  exact volume_reduction he he1 v hw

#print axioms volume_reduction
#print axioms tube_algebraic
end Arnold1987
