import IterBase
/-! Closure of weighted moments under odd-dimensional spherical lifts. -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory
open scoped Classical
variable {X E : Type} {A : (X → ℝ) → Prop} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Polynomial in the spatial coordinates, with constructible coefficients. -/
inductive Weight (A : (X → ℝ) → Prop) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (X → E → ℝ) → Prop where
  | coeff {f} (h : Built A f) : Weight A E (fun x _ => f x)
  | lin (l : E →ₗ[ℝ] ℝ) : Weight A E (fun _ z => l z)
  | add {f g} (hf : Weight A E f) (hg : Weight A E g) : Weight A E (fun x z => f x z + g x z)
  | mul {f g} (hf : Weight A E f) (hg : Weight A E g) : Weight A E (fun x z => f x z * g x z)

variable [MeasureSpace E]

def moment (K : Set E) (B : E →ₗ[ℝ] ℝ) (t : ℝ) (w : E → ℝ) : ℝ :=
  ∫ u, if u ∈ K ∧ B u ≤ t then w u else 0

def Good (K : Set E) : Prop :=
  ∀ {X : Type} {A : (X → ℝ) → Prop} (B : X → E →ₗ[ℝ] ℝ) (t : X → ℝ) (w : X → E → ℝ),
    (∀ y, Built A (fun x => B x y)) → Built A t → Weight A E w →
    Built A (fun x => moment K (B x) (t x) (w x))

abbrev Axis (h : ℕ) := ℝ × Transverse h
def lift (h : ℕ) (R : ℝ) (K : Set (ℝ × E)) : Set (Axis (h+1) × E) :=
  {u | (RadialEven.rad u.1.1 u.1.2 - R, u.2) ∈ K}

def ball (d : ℕ) (e : ℝ) : Set (Axis d) := {u | u.1^2 + ‖u.2‖^2 ≤ e^2}

def axisCut (d : ℕ) (a : ℝ) : Axis d →ₗ[ℝ] ℝ := a • LinearMap.fst ℝ ℝ (Transverse d)
def straight (d : ℕ) (a : ℝ) (B : E →ₗ[ℝ] ℝ) : Axis d × E →ₗ[ℝ] ℝ :=
  (axisCut d a).coprod B
def affine (a : ℝ) (B : E →ₗ[ℝ] ℝ) : ℝ × E →ₗ[ℝ] ℝ :=
  (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).coprod B
