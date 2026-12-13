import IterWeights
import IterCompact
import IterStep

/-! # Reduction of lifted moments to separated homogeneous pieces -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory
open scoped Classical
variable {X E F : Type} {A : (X → ℝ) → Prop} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private def TensorTerm (A : (X → ℝ) → Prop) (w : X → F × E → ℝ) : Prop :=
  ∃ (f : X → F → ℝ) (g : X → E → ℝ), Weight A F f ∧ Weight A E g ∧
    w = fun x z => f x z.1 * g x z.2

private theorem tensor_mul (f g : X → F × E → ℝ) (hf : TensorTerm A f) (hg : TensorTerm A g) :
    TensorTerm A (fun x z => f x z * g x z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hf
  obtain ⟨a,b,ha,hb,rfl⟩ := hg
  exact ⟨_,_,hu.mul ha,hv.mul hb,by funext x z; ring⟩

private theorem expand_tensor {w : X → F × E → ℝ} (hw : Weight A (F × E) w) :
    Expansion A (TensorTerm A) w := by
  induction hw with
  | coeff h =>
    exact .atom (.coeff h) ⟨_,_,.coeff h,.coeff (.const 1),by simp⟩
  | lin l =>
    let L := l.comp (LinearMap.inl ℝ F E)
    let R := l.comp (LinearMap.inr ℝ F E)
    let l₁ := L.comp (LinearMap.fst ℝ F E)
    let l₂ := R.comp (LinearMap.snd ℝ F E)
    have he : (fun _ : X => fun z => l z) = (fun _ z => l₁ z + l₂ z) := by
      funext x z
      change l z = l (z.1,0) + l (0,z.2)
      rw [← map_add]
      simp
    rw [he]
    apply Expansion.add
    · exact .atom (.lin l₁) ⟨_,_,.lin L,.coeff (.const 1),by simp; rfl⟩
    · exact .atom (.lin l₂) ⟨_,_,.coeff (.const 1),.lin R,by simp; rfl⟩
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k tensor_mul

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsLocallyFiniteMeasure (volume : Measure E)]

theorem moment_plus {D : Set E} (hc : IsCompact D) (B : E →ₗ[ℝ] ℝ) (t : ℝ)
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    moment D B t (fun z => f z + g z) = moment D B t f + moment D B t g := by
  unfold moment
  rw [← integral_add (moment_integrable hc B t hf) (moment_integrable hc B t hg)]
  apply integral_congr_ae
  filter_upwards with z
  split <;> simp

theorem pieces_suffice (h : ℕ) (D : Set (Axis (h+1) × E)) (hc : IsCompact D)
    (B : X → (Axis (h+1) × E) →ₗ[ℝ] ℝ) (t : X → ℝ) (w : X → Axis (h+1) × E → ℝ)
    (hw : Weight A (Axis (h+1) × E) w)
    (hp : ∀ (i n : ℕ) (g : Transverse (h+1) → ℝ) (U : X → E → ℝ),
      Continuous g → (∀ (c : ℝ) z, g (c • z) = c^n * g z) → Weight A E U →
      Built A (fun x => moment D (B x) (t x) (piece i g U x))) :
    Built A (fun x => moment D (B x) (t x) (w x)) := by
  apply (expand_tensor hw).cases_of (fun W => Built A (fun x => moment D (B x) (t x) (W x)))
  · intro f g hf hg h₁ h₂
    simpa only [fun x => moment_plus hc (B x) (t x) (hf.cont x) (hg.cont x)] using h₁.add h₂
  rintro _ ⟨f,U,hf,hU,rfl⟩
  apply hf.axis_cases (fun W => Built A (fun x =>
    moment D (B x) (t x) (fun z => W x z.1 * U x z.2)))
  · intro f g hf hg h₁ h₂
    have hc₁ (x : X) : Continuous (fun z : Axis (h+1) × E => f x z.1 * U x z.2) :=
      ((hf.cont x).comp continuous_fst).mul ((hU.cont x).comp continuous_snd)
    have hc₂ (x : X) : Continuous (fun z : Axis (h+1) × E => g x z.1 * U x z.2) :=
      ((hg.cont x).comp continuous_fst).mul ((hU.cont x).comp continuous_snd)
    simpa only [add_mul,fun x => moment_plus hc (B x) (t x) (hc₁ x) (hc₂ x)] using h₁.add h₂
  · intro i n g c hg hs ha
    have eq (x : X) : (fun z : Axis (h+1) × E =>
        (z.1.1^i * g z.1.2) * c x * U x z.2) = piece i g (fun x z => c x * U x z) x := by
      funext z; unfold piece; ring
    simp_rw [eq]
    exact hp i n g _ hg hs ((Weight.coeff ha).mul hU)

#print axioms pieces_suffice
end Arnold1987.Iter
