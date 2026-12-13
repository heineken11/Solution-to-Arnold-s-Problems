import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
namespace Arnold1987
open MeasureTheory

section Involutive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

private theorem mp_invol (L : E →ₗ[ℝ] E) (hL : Function.Involutive L) :
    MeasurePreserving L volume volume := by
  have hsq : L ^ 2 = 1 := by
    rw [sq]
    exact LinearMap.ext (fun x => hL x)
  have hdet : (LinearMap.det L) ^ 2 = 1 := by
    rw [← map_pow, hsq, map_one]
  have hne : LinearMap.det L ≠ 0 := by
    intro h
    simp [h] at hdet
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne]
  rcases sq_eq_one_iff.mp hdet with h|h <;> simp [h]

private theorem integral_invol (L : E →ₗ[ℝ] E) (hL : Function.Involutive L) (g : E → ℝ) :
    (∫ x, g x) = ∫ x, g (L x) := by
  have hm := L.continuous_of_finiteDimensional.measurable
  let e : E ≃ᵐ E := {
    toFun := L
    invFun := L
    left_inv := hL
    right_inv := hL
    measurable_toFun := hm
    measurable_invFun := hm
  }
  exact ((mp_invol L hL).integral_comp e.measurableEmbedding g).symm

end Involutive

local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × (ℝ × ℝ))) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))

private def plane (a b : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (a*x.1 + b*x.2, b*x.1 - a*x.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

private theorem plane_inv (a b : ℝ) (h : a^2+b^2=1) :
    Function.Involutive (plane a b) := by
  intro x
  apply Prod.ext
  · change a*(a*x.1+b*x.2) + b*(b*x.1-a*x.2) = x.1
    linear_combination x.1*h
  · change b*(a*x.1+b*x.2) - a*(b*x.1-a*x.2) = x.2
    linear_combination x.2*h

private def firstTwo (a b : ℝ) : (ℝ × (ℝ × ℝ)) →ₗ[ℝ] (ℝ × (ℝ × ℝ)) where
  toFun x := (a*x.1 + b*x.2.1, b*x.1 - a*x.2.1, x.2.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

private theorem firstTwo_inv (a b : ℝ) (h : a^2+b^2=1) :
    Function.Involutive (firstTwo a b) := by
  intro x
  have he := plane_inv a b h (x.1, x.2.1)
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext h₁ (Prod.ext h₂ rfl)

/-- The change of coordinates on the first two variables is measure preserving. -/
theorem measurePreserving_reflect12 (α β : ℝ) (hu : α^2+β^2=1) :
    MeasurePreserving
      (fun x : ℝ × (ℝ × ℝ) => (α*x.1+β*x.2.1, β*x.1-α*x.2.1, x.2.2))
      volume volume :=
  mp_invol _ (firstTwo_inv α β hu)

/-- Reflect in the first two coordinates, with no regularity required of the integrand. -/
theorem reflect12 (α β : ℝ) (hu : α^2+β^2=1) (g : ℝ × (ℝ × ℝ) → ℝ) :
    (∫ x, g x) = ∫ x : ℝ × (ℝ × ℝ), g (α*x.1+β*x.2.1, β*x.1-α*x.2.1, x.2.2) :=
  integral_invol _ (firstTwo_inv α β hu) g

private theorem reflect23 (α β : ℝ) (hu : α^2+β^2=1) (g : ℝ × (ℝ × ℝ) → ℝ) :
    (∫ x, g x) = ∫ x : ℝ × (ℝ × ℝ), g (x.1, α*x.2.1+β*x.2.2, β*x.2.1-α*x.2.2) := by
  let L : (ℝ × (ℝ × ℝ)) →ₗ[ℝ] (ℝ × (ℝ × ℝ)) :=
    LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (plane α β)
  have ih : Function.Involutive L := fun x => Prod.ext rfl (plane_inv α β hu x.2)
  exact integral_invol _ ih g

private theorem choose_plane (p q : ℝ) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ p = Real.sqrt (p^2+q^2)*a ∧ q = Real.sqrt (p^2+q^2)*b := by
  let n := Real.sqrt (p^2+q^2)
  have hn : n^2 = p^2+q^2 := Real.sq_sqrt (by positivity)
  by_cases he : n = 0
  · have hp : p = 0 := by nlinarith [sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p]
    exact ⟨1, 0, by norm_num, by simp [hp, hq], by simp [hq]⟩
  refine ⟨p/n, q/n, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, ← hn, div_self (pow_ne_zero 2 he)]
  · change p = n * (p/n)
    field_simp
  · change q = n * (q/n)
    field_simp

private theorem unit_plane_sq (a b : ℝ) (hu : a^2 + b^2 = 1) (x y : ℝ) :
    (a*x+b*y)^2 + (b*x-a*y)^2 = x^2 + y^2 := by
  linear_combination (x^2+y^2)*hu

private theorem unit_plane_dot (p q a b n : ℝ)
    (hu : a^2 + b^2 = 1) (hp : p = n*a) (hq : q = n*b) (x y : ℝ) :
    p * (a*x+b*y) + q * (b*x-a*y) = n*x := by
  rw [hp, hq]
  linear_combination n*x*hu

/-- Align a linear functional on a plane with the first coordinate, preserving radius. -/
theorem rotate2 (p q : ℝ) (f : ℝ → ℝ → ℝ) :
    (∫ x : ℝ × ℝ, f (x.1^2+x.2^2) (p*x.1+q*x.2)) =
     ∫ x : ℝ × ℝ, f (x.1^2+x.2^2) (Real.sqrt (p^2+q^2)*x.1) := by
  obtain ⟨a, b, hu, hp, hq⟩ := choose_plane p q
  refine (integral_invol _ (plane_inv a b hu)
    (fun x => f (x.1^2+x.2^2) (p*x.1+q*x.2))).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change f ((a*x.1+b*x.2)^2 + (b*x.1-a*x.2)^2)
    (p*(a*x.1+b*x.2) + q*(b*x.1-a*x.2)) = _
  rw [unit_plane_sq a b hu, unit_plane_dot p q a b _ hu hp hq]

/-- Align a linear functional in three dimensions by two plane reflections.
The zero functional and both degenerate intermediate projections are included. -/
theorem rotate3 (p q r : ℝ) (f : ℝ → ℝ → ℝ) :
    (∫ x : ℝ × (ℝ × ℝ), f (x.1^2+x.2.1^2+x.2.2^2) (p*x.1+q*x.2.1+r*x.2.2)) =
     ∫ x : ℝ × (ℝ × ℝ), f (x.1^2+x.2.1^2+x.2.2^2) (Real.sqrt (p^2+q^2+r^2)*x.1) := by
  let n := Real.sqrt (q^2+r^2)
  have hn : n^2 = q^2+r^2 := Real.sq_sqrt (by positivity)
  obtain ⟨a, b, hu, hq, hr⟩ := choose_plane q r
  obtain ⟨c, d, hv, hp, hn'⟩ := choose_plane p n
  calc
    _ = ∫ x : ℝ × (ℝ × ℝ), f (x.1^2+x.2.1^2+x.2.2^2) (p*x.1+n*x.2.1) := by
        refine (reflect23 a b hu (fun x =>
          f (x.1^2+x.2.1^2+x.2.2^2) (p*x.1+q*x.2.1+r*x.2.2))).trans ?_
        apply integral_congr_ae
        filter_upwards with x
        rw [add_assoc, unit_plane_sq a b hu, ← add_assoc, add_assoc (p*x.1),
          unit_plane_dot q r a b n hu hq hr]
    _ = _ := by
        refine (reflect12 c d hv (fun x =>
          f (x.1^2+x.2.1^2+x.2.2^2) (p*x.1+n*x.2.1))).trans ?_
        apply integral_congr_ae
        filter_upwards with x
        rw [unit_plane_sq c d hv, unit_plane_dot p n c d _ hv hp hn', hn, ← add_assoc (p^2)]

#print axioms measurePreserving_reflect12
#print axioms reflect12
#print axioms rotate2
#print axioms rotate3

end Arnold1987
