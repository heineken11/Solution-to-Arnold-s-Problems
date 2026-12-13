import IterDefs

/-! # Reduction of polynomial weights to products of homogeneous factors -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory
variable {X E : Type} {A : (X → ℝ) → Prop} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : X → E → ℝ}

theorem Weight.cont [FiniteDimensional ℝ E] (hw : Weight A E w) (x : X) :
    Continuous (w x) := by
  induction hw with
  | coeff => exact continuous_const
  | lin l => exact l.continuous_of_finiteDimensional
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

inductive Expansion (A : (X → ℝ) → Prop) (M : (X → E → ℝ) → Prop) :
    (X → E → ℝ) → Prop where
  | atom {f} (h : Weight A E f) (p : M f) : Expansion A M f
  | add {f g} (h : Expansion A M f) (k : Expansion A M g) :
    Expansion A M (fun x z => f x z + g x z)

variable {M : (X → E → ℝ) → Prop} {f g : X → E → ℝ}

theorem Expansion.weight (h : Expansion A M f) : Weight A E f := by
  induction h with
  | atom h _ => exact h
  | add _ _ h k => exact h.add k

theorem Expansion.mul (h : Expansion A M f) (k : Expansion A M g)
    (hm : ∀ f g, M f → M g → M (fun x z => f x z * g x z)) :
    Expansion A M (fun x z => f x z * g x z) := by
  induction h with
  | add _ _ h k => simp only [add_mul]; exact h.add k
  | atom h p =>
    induction k with
    | atom k q => exact .atom (h.mul k) (hm _ _ p q)
    | add _ _ h k => simp only [mul_add]; exact h.add k

theorem Expansion.cases_of (hw : Expansion A M w) (P : (X → E → ℝ) → Prop)
    (hadd : ∀ f g, Weight A E f → Weight A E g → P f → P g → P (fun x z => f x z + g x z))
    (hmono : ∀ f, M f → P f) : P w := by
  induction hw with
  | atom _ p => exact hmono _ p
  | add h k hp hq => exact hadd _ _ h.weight k.weight hp hq

variable {d : ℕ}

private def AxisTerm (A : (X → ℝ) → Prop) (f : X → Axis d → ℝ) : Prop :=
  ∃ (i j : ℕ) (g : Transverse d → ℝ) (U : X → ℝ), Continuous g ∧
    (∀ (c : ℝ) z, g (c • z) = c ^ j * g z) ∧ Built A U ∧
    f = fun x z => (z.1^i * g z.2) * U x

private theorem axis_mul (f g : X → Axis d → ℝ) (hf : AxisTerm A f) (hg : AxisTerm A g) :
    AxisTerm A (fun x z => f x z * g x z) := by
  obtain ⟨i,j,u,a,hu,hs,ha,rfl⟩ := hf
  obtain ⟨k,l,v,b,hv,ht,hb,rfl⟩ := hg
  refine ⟨i+k,j+l,fun z => u z * v z,fun x => a x * b x,hu.mul hv,?_,ha.mul hb,?_⟩
  · intro c z
    dsimp; rw [hs,ht,pow_add]; ring
  · funext x z; rw [pow_add]; ring

private theorem expand_axis {w : X → Axis d → ℝ} (hw : Weight A (Axis d) w) :
    Expansion A (AxisTerm A) w := by
  induction hw with
  | coeff h =>
    exact .atom (.coeff h) ⟨0,0,fun _ => 1,_,continuous_const,by simp,h,by simp⟩
  | lin l =>
    let L := l.comp (LinearMap.inr ℝ ℝ (Transverse d))
    let l₁ := l (1,0) • LinearMap.fst ℝ ℝ (Transverse d)
    let l₂ := L.comp (LinearMap.snd ℝ ℝ (Transverse d))
    have he : (fun _ : X => fun z => l z) = (fun _ z => l₁ z + l₂ z) := by
      funext x z
      change l z = l (1,0) * z.1 + l (0,z.2)
      rw [mul_comm (l (1,0)) z.1, ← smul_eq_mul z.1 (l (1,0)), ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [he]
    apply Expansion.add
    · exact .atom (.lin l₁) ⟨1,0,fun _ => 1,_,continuous_const,by simp,
        .const (l (1,0)),by funext x z; change l (1,0) * z.1 = _; simp [mul_comm]⟩
    · exact .atom (.lin l₂) ⟨0,1,L,_,L.continuous_of_finiteDimensional,
        by intro c z; simp, .const 1,by funext x z; change L z.2 = _; simp⟩
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k axis_mul

theorem Weight.axis_cases {w : X → Axis d → ℝ} (hw : Weight A (Axis d) w)
    (P : (X → Axis d → ℝ) → Prop)
    (hadd : ∀ f g, Weight A (Axis d) f → Weight A (Axis d) g → P f → P g →
      P (fun x z => f x z + g x z))
    (hmono : ∀ (i j : ℕ) (g : Transverse d → ℝ) (U : X → ℝ), Continuous g →
      (∀ c : ℝ, ∀ z, g (c • z) = c ^ j * g z) → Built A U →
      P (fun x z => (z.1^i * g z.2) * U x)) : P w := by
  apply (expand_axis hw).cases_of P hadd
  rintro _ ⟨i,j,g,U,hg,hs,hU,rfl⟩
  exact hmono i j g U hg hs hU

#print axioms Weight.axis_cases
end Arnold1987.Iter
