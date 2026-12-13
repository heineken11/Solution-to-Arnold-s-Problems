import IterAlign

/-! Reduction of weighted ball moments and moments on a spherical lift to
a cut aligned with the first axis. -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory
open scoped Classical RealInnerProductSpace
variable {X E : Type} {A : (X → ℝ) → Prop} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rotate_ball {d : ℕ} (e : ℝ) (B : X → Axis d →ₗ[ℝ] ℝ)
    (t : X → ℝ) (w : X → Axis d → ℝ)
    (hB : ∀ y, Built A (fun x => B x y)) (hw : Weight A (Axis d) w) :
    ∃ (a : X → ℝ) (u : X → Axis d → ℝ), Built A a ∧ (∀ x, 0 ≤ a x) ∧ Weight A (Axis d) u ∧
      ∀ x, moment (ball d e) (B x) (t x) (w x) =
        moment (ball d e) (axisCut d (a x)) (t x) (u x) := by
  obtain ⟨M,a,b,hM,hM0,hu,hR,hal⟩ := align_axes B hB
  let R (x : X) := axisReflection (a x) (b x)
  refine ⟨M,fun x y => w x (R x y),hM,hM0,weight_change R hR hw,?_⟩
  intro x
  obtain ⟨hp,he⟩ := axisReflection_measure (a x) (b x) (hu x)
  unfold moment
  rw [← hp.integral_comp he (fun z => if z ∈ ball d e ∧ B x z ≤ t x then w x z else 0)]
  apply integral_congr_ae
  filter_upwards with z
  have hh : R x z ∈ ball d e ↔ z ∈ ball d e := by
    simp only [R,ball, Set.mem_setOf, axisReflection_apply, reflect_square _ _ (hu x)]
  change (if R x z ∈ ball d e ∧ B x (R x z) ≤ t x then w x (R x z) else 0) = _
  rw [hh, show B x (R x z) = axisCut d (M x) z from hal x z]

variable [FiniteDimensional ℝ E] [MeasureSpace E] [SigmaFinite (volume : Measure E)]

theorem rotate_lift {h : ℕ} (R : ℝ) (K : Set (ℝ × E))
    (B : X → Axis (h+1) × E →ₗ[ℝ] ℝ) (t : X → ℝ) (w : X → Axis (h+1) × E → ℝ)
    (hB : ∀ y, Built A (fun x => B x y)) (hw : Weight A (Axis (h+1) × E) w) :
    ∃ (a : X → ℝ) (u : X → Axis (h+1) × E → ℝ) (L : X → E →ₗ[ℝ] ℝ),
      Built A a ∧ (∀ x, 0 ≤ a x) ∧ Weight A (Axis (h+1) × E) u ∧
      (∀ y, Built A (fun x => L x y)) ∧ ∀ x, moment (lift h R K) (B x) (t x) (w x) =
        moment (lift h R K) (straight (h+1) (a x) (L x)) (t x) (u x) := by
  let D (x : X) := (B x).comp (LinearMap.inl ℝ (Axis (h+1)) E)
  let L (x : X) := (B x).comp (LinearMap.inr ℝ (Axis (h+1)) E)
  obtain ⟨M,a,b,hM,hM0,hu,hR,hal⟩ := align_axes D (A := A) (fun y => hB (y,0))
  let T (x : X) := axisReflection (a x) (b x)
  let P (x : X) := (T x).prodMap (LinearMap.id : E →ₗ[ℝ] E)
  have hP (z : Axis (h+1) × E) (l : Axis (h+1) × E →ₗ[ℝ] ℝ) :
      Built A (fun x => l (P x z)) := by
    have hh (x : X) : P x z = (T x z.1, (0:E)) + (0,z.2) := by simp [P]
    simp_rw [hh,map_add]
    exact (hR z.1 (l.comp (LinearMap.inl ℝ (Axis (h+1)) E))).add (Built.const _)
  refine ⟨M,fun x y => w x (P x y), L,hM,hM0,weight_change P hP hw,fun y => hB (0,y),?_⟩
  intro x
  obtain ⟨hp,he⟩ := axisReflection_measure (a x) (b x) (hu x)
  have hm : MeasurePreserving (P x) volume volume :=
    hp.prod (MeasurePreserving.id (volume : Measure E))
  have hg : MeasurableEmbedding (P x) := he.prodMap MeasurableEmbedding.id
  unfold moment
  rw [← hm.integral_comp hg (fun z => if z ∈ lift h R K ∧ B x z ≤ t x then w x z else 0)]
  apply integral_congr_ae
  filter_upwards with z
  have hh : P x z ∈ lift h R K ↔ z ∈ lift h R K := by
    simp only [P,T,lift, Set.mem_setOf, RadialEven.rad, LinearMap.prodMap_apply, LinearMap.id_apply,
      axisReflection_apply, reflect_square _ _ (hu x)]
  have heq : B x (P x z) = straight (h+1) (M x) (L x) z := by
    rw [show P x z = (T x z.1, (0:E)) + (0,z.2) by simp [P], map_add]
    exact congrArg (fun c => c + L x z.2) (hal x z.1)
  rw [hh,heq]

#print axioms rotate_ball
#print axioms rotate_lift
end Arnold1987.Iter
