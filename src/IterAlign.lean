import IterDefs
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A family of reflections aligning arbitrary linear forms with an axis.
The finite-basis argument also keeps track of all polynomial weights. -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory
open scoped RealInnerProductSpace
variable {X E : Type} {A : (X → ℝ) → Prop} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ}

private lemma sumBuilt {ι : Type} (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i, Built A (f i)) :
    Built A (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Built.const (A := A) 0
  | @insert i s hi ih => simpa [hi] using (hf i).add ih

private lemma sumWeight {ι : Type} (s : Finset ι) (f : ι → X → E → ℝ)
    (hf : ∀ i, Weight A E (f i)) : Weight A E (fun x z => ∑ i ∈ s, f i x z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Weight.coeff (E := E) (Built.const (A := A) 0)
  | @insert i s hi ih => simpa [hi] using (hf i).add ih

lemma linearWeight [FiniteDimensional ℝ E] (B : X → E →ₗ[ℝ] ℝ)
    (hB : ∀ y, Built A (fun x => B x y)) : Weight A E (fun x y => B x y) := by
  let b := Module.finBasis ℝ E
  have he (x : X) (y : E) : B x y = ∑ i, b.coord i y * B x (b i) := by
    conv => lhs; rw [← b.sum_repr y]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  rw [show (fun x y => B x y) = (fun x y => ∑ i, b.coord i y * B x (b i)) from funext (fun x => funext (he x))]
  exact sumWeight _ (fun i x y => b.coord i y * B x (b i))
    (fun i => (Weight.lin _).mul (Weight.coeff (hB _)))

lemma weight_change [FiniteDimensional ℝ E] (R : X → E →ₗ[ℝ] E)
    (hR : ∀ y (l : E →ₗ[ℝ] ℝ), Built A (fun x => l (R x y)))
    {w : X → E → ℝ} (hw : Weight A E w) : Weight A E (fun x y => w x (R x y)) := by
  induction hw with
  | coeff h => exact Weight.coeff h
  | lin l => exact linearWeight (fun x => l.comp (R x)) (fun y => hR y l)
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g

private def dual (B : Transverse d →ₗ[ℝ] ℝ) : Transverse d :=
  (InnerProductSpace.toDual ℝ _).symm B.toContinuousLinearMap

private lemma dual_eq (B : Transverse d →ₗ[ℝ] ℝ) (y : Transverse d) :
    ⟪dual B,y⟫ = B y := InnerProductSpace.toDual_symm_apply

private lemma norm_built (q : X → Transverse d) (hq : ∀ y, Built A (fun x => ⟪q x,y⟫)) :
    Built A (fun x => ‖q x‖^2) := by
  let b := stdOrthonormalBasis ℝ (Transverse d)
  have he (x : X) : ‖q x‖^2 = ∑ i, ⟪q x,b i⟫ * ⟪q x,b i⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b i) (q x)]
  simp_rw [he]
  exact sumBuilt _ (fun i x => ⟪q x,b i⟫ * ⟪q x,b i⟫) (fun _ => (hq _).mul (hq _))

private lemma reflect_built (a : X → ℝ) (b : X → Transverse d)
    (ha : Built A a) (hb : ∀ y, Built A (fun x => ⟪b x,y⟫))
    (w : Axis d) (l : Axis d →ₗ[ℝ] ℝ) :
    Built A (fun x => l (axisReflection (a x) (b x) w)) := by
  let r (x : X) := a x * w.1 + ⟪b x,w.2⟫
  let s (x : X) := (w.1-r x)/(1-a x)
  have hr : Built A r := (ha.mul (Built.const _)).add (hb w.2)
  have hs : Built A s := ((Built.const _).sub hr).div ((Built.const _).sub ha)
  have hl : Built A (fun x => l (0,b x)) := by
    let l' := l.comp (LinearMap.inr ℝ ℝ (Transverse d))
    have he (x : X) : ⟪b x,dual l'⟫ = l (0,b x) := by
      rw [real_inner_comm, dual_eq]
      rfl
    simpa only [he] using hb (dual l')
  have he (x : X) : l (axisReflection (a x) (b x) w) =
      r x * l (1,0) + (l (0,w.2) + s x * l (0,b x)) := by
    have hh : axisReflection (a x) (b x) w =
        r x • ((1,0) : Axis d) + ((0,w.2) + s x • ((0,b x) : Axis d)) := by
      simp [axisReflection_apply,r,s]
    rw [hh,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  simp_rw [he]
  exact (hr.mul (Built.const _)).add ((Built.const _).add (hs.mul hl))

theorem align_axes (B : X → Axis d →ₗ[ℝ] ℝ) (hB : ∀ y, Built A (fun x => B x y)) :
    ∃ (M a : X → ℝ) (b : X → Transverse d), Built A M ∧ (∀ x, 0 ≤ M x) ∧
      (∀ x, (a x)^2+‖b x‖^2=1) ∧
      (∀ w (l : Axis d →ₗ[ℝ] ℝ), Built A (fun x => l (axisReflection (a x) (b x) w))) ∧
      ∀ x w, B x (axisReflection (a x) (b x) w) = M x*w.1 := by
  let p (x : X) := B x (1,0)
  let q (x : X) := dual ((B x).comp (LinearMap.inr ℝ ℝ (Transverse d)))
  have hp : Built A p := hB _
  have hq (y : Transverse d) : Built A (fun x => ⟪q x,y⟫) := by
    simp only [q,dual_eq,LinearMap.comp_apply,LinearMap.inr_apply]
    exact hB _
  let M (x : X) := Real.sqrt ((p x)^2+‖q x‖^2)
  let a (x : X) := if 0 < M x then p x / M x else 1
  let b (x : X) := (M x)⁻¹ • q x
  have hM : Built A M := ((hp.pow 2).add (norm_built q hq)).sqrt
  have ha : Built A a := hM.cond (hp.div hM) (Built.const _)
  have hb (y : Transverse d) : Built A (fun x => ⟪b x,y⟫) := by
    simp only [b,real_inner_smul_left]
    exact hM.inv.mul (hq y)
  have hs (x : X) : (M x)^2 = (p x)^2+‖q x‖^2 := Real.sq_sqrt (by positivity)
  have hu (x : X) : (a x)^2+‖b x‖^2=1 := by
    by_cases h : 0 < M x
    · simp only [a,b,if_pos h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,div_pow]
      field_simp
      linarith [hs x]
    · have h0 := le_antisymm (not_lt.mp h) (show 0 ≤ M x from Real.sqrt_nonneg _)
      simp [a,b,h0]
  refine ⟨M,a,b,hM,fun _ => Real.sqrt_nonneg _,hu,reflect_built a b ha hb,?_⟩
  intro x w
  have hdot (v : ℝ) (z : Transverse d) :
      B x (v,z) = M x * (a x*v + ⟪b x,z⟫) := by
    have he : B x (v,z) = v*p x + ⟪q x,z⟫ := by
      rw [show (v,z) = v • ((1,0) : Axis d) + (0,z) by simp, map_add, map_smul, smul_eq_mul]
      simp only [q,dual_eq]
      rfl
    rw [he]
    by_cases h : 0 < M x
    · simp only [a,b,if_pos h,real_inner_smul_left]
      field_simp
    · have h0 := le_antisymm (not_lt.mp h) (show 0 ≤ M x from Real.sqrt_nonneg _)
      have hp0 : p x = 0 := by nlinarith [hs x,sq_nonneg ‖q x‖]
      have hq0 : q x = 0 := norm_eq_zero.mp (by nlinarith [hs x])
      simp [hp0,hq0,h0]
  rw [axisReflection_apply, hdot, reflect_first _ _ (hu x)]

#print axioms align_axes
end Arnold1987.Iter
