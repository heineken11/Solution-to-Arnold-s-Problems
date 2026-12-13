import HyperDeform
import HyperbolicTarget

/-! # Strong deformation retraction of every component for D > 1

The model phase is aligned at the origin. This choice makes the deformation fix
its target pointwise, and gives a global continuity proof via HyperDeform.
-/
noncomputable section
namespace ArnoldHyper
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace Deform

variable {D a p t : ℝ} {n : ℕ} {u l : ℝ → ℝ} {F : ℝ → ℝ}

def aligned (D a : ℝ) (n : ℕ) (u : ℝ → ℝ) := shift (Model.u D a n) (invFun u 0)

theorem coord_formula (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π)) (h : Data D p u l)
    (a : ℝ) (n : ℕ) (t : ℝ) :
    coord D a n t (rebuild D u l) = blend t u (aligned D a n u) ∘ invFun u := by
  ext x
  have hh := slope_integral hD (h.rebuild_hyper hD hp) (h.phase hD) a n x
  rw [coord,hh, comp_apply,blend,invFun_eq (h.bij.2 x)]
  rfl

theorem coord_regular (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π))
    (h : Data D p u l) (g : Data D p (Model.u D a n) (Model.l D a n))
    (ht : t ∈ Icc (0:ℝ) 1) :
    (∀ x, 0 < deriv (coord D a n t (rebuild D u l)) x) ∧
     Bijective (coord D a n t (rebuild D u l)) := by
  rw [coord_formula hD hp h]
  have hg := h.blend_valid (g.shift_valid (invFun u 0)) ht
  change (∀ x, 0 < deriv (blend t u (shift (Model.u D a n) (invFun u 0)) ∘ invFun u) x) ∧ _
  refine ⟨?_, hg.bij.comp ⟨(rightInverse_invFun h.bij.2).injective, invFun_surjective h.bij.1⟩⟩
  intro x
  have hi := (inv_facts h.smu h.pos h.bij).2 x
  rw [((diff hg.smu _).comp x hi).deriv]
  exact mul_pos (hg.pos _) (inv_pos.mpr (h.pos _))

theorem deform_formula (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π))
    (h : Data D p u l) (g : Data D p (Model.u D a n) (Model.l D a n))
    (ht : t ∈ Icc (0:ℝ) 1) :
    deform D a n t (rebuild D u l) =
      rebuild D (blend t u (aligned D a n u)) (blend t l (Model.l D a n)) := by
  have hg := h.blend_valid (g.shift_valid (invFun u 0)) ht
  have hb : Bijective (blend t u (aligned D a n u)) := hg.bij
  have hc := (coord_regular hD hp h g ht).2
  ext y
  obtain ⟨s,rfl⟩ := hb.2 y
  have h1 : invFun (coord D a n t (rebuild D u l)) (blend t u (aligned D a n u) s) =
      u s := by
    apply hc.1
    rw [invFun_eq (hc.2 _),coord_formula hD hp h,comp_apply,leftInverse_invFun h.bij.1]
  have h2 := h.phase hD
  have h3 : aim D a n (rebuild D u l) (u s) = Model.l D a n s := by
    rw [aim,profile_eq h2,leftInverse_invFun h.bij.1]
    rfl
  have h4 : logR D (rebuild D u l) (u s) = l s := by
    rw [logR_eq h2,comp_apply,leftInverse_invFun h.bij.1]
  rw [deform, h1,value,h3,h4,rebuild,rebuild,leftInverse_invFun h.bij.1,
    leftInverse_invFun hb.1,blend,show (1-t)*l s + t*Model.l D a n s =
      l s + t*(Model.l D a n s - l s) by ring,Real.exp_add]
  ring

theorem deform_start (D a : ℝ) (n : ℕ) (F : ℝ → ℝ) : deform D a n 0 F = F := by
  have hc : coord D a n 0 F = id := by ext x; simp [coord]
  ext x
  have he : invFun (id : ℝ → ℝ) x = x := leftInverse_invFun injective_id x
  simp [deform,hc,value,he]

theorem deform_end (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π))
    (h : Data D p u l) (g : Data D p (Model.u D a n) (Model.l D a n)) :
    deform D a n 1 (rebuild D u l) = rebuild D (aligned D a n u) (Model.l D a n) := by
  rw [deform_formula hD hp h g (right_mem_Icc.mpr zero_le_one)]
  have hb (v w : ℝ → ℝ) : blend 1 v w = w := by ext x; simp [blend]
  rw [hb,hb]

theorem deform_fixed (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π))
    (g : Data D p (Model.u D a n) (Model.l D a n)) (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) :
    deform D a n t (rebuild D (shift (Model.u D a n) s) (Model.l D a n)) =
      rebuild D (shift (Model.u D a n) s) (Model.l D a n) := by
  have hu := g.shift_valid s
  have he : invFun (shift (Model.u D a n) s) 0 = s := by
    apply hu.bij.1
    rw [invFun_eq (hu.bij.2 0), shift, sub_self]
  have hb (v : ℝ → ℝ) : blend t v v = v := by ext x; unfold blend; ring
  rw [deform_formula hD hp hu g ht, aligned, he, hb, hb]

theorem deform_hyper (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π))
    (g : Data D p (Model.u D a n) (Model.l D a n)) (ht : t ∈ Icc (0:ℝ) 1)
    (hf : Hyper D F) (hF : turn D F = p) :
    Hyper D (deform D a n t F) ∧ turn D (deform D a n t F) = p := by
  obtain ⟨u,l,h,rfl'⟩ := hf.to_data hD
  rw [hF] at h
  rw [← rfl', deform_formula hD hp h g ht]
  have hh := h.blend_valid (g.shift_valid (invFun u 0)) ht
  have hy := hh.rebuild_hyper hD hp
  exact ⟨hy,(hh.phase hD).turn_eq hy⟩

theorem family_deform {X : Type} [TopologicalSpace X] {f : X → ℝ → ℝ} {v : X → ℝ}
    (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π))
    (g : Data D p (Model.u D a n) (Model.l D a n))
    (ht : Continuous v) (hv : ∀ x, v x ∈ Icc (0:ℝ) 1)
    (hf : Family f) (hy : ∀ x, Hyper D (f x)) (hF : ∀ x, turn D (f x) = p) :
    Family (fun x => deform D a n (v x) (f x)) := by
  have hh (x : X) : (∀ y, 0 < deriv (coord D a n (v x) (f x)) y) ∧
      Bijective (coord D a n (v x) (f x)) := by
    obtain ⟨u,l,h,he⟩ := (hy x).to_data hD
    rw [hF x] at h
    rw [← he]
    exact coord_regular hD hp h g (hv x)
  exact (value_fam hf hy ht a n).comp
    ((coord_fam hD hf hy ht a n).inverse (fun x => (hh x).1) (fun x => (hh x).2))

end Deform

/-- Strong deformation retraction in the topology of convergence of all derivatives
on compact intervals. Every intermediate map stays in the indicated component.
The last clause fixes every point of the target circle for all times. -/
def RetractsOntoCircle {D : ℝ} (f : Space D) : Prop :=
  ∃ S : Set (Space D), S ⊆ connectedComponent f ∧ Nonempty (Circle ≃ₜ S) ∧
   ∃ H : Icc (0:ℝ) 1 × (connectedComponent f) → Space D, Continuous H ∧
    (∀ p, H p ∈ connectedComponent f) ∧
    (∀ x, H (⟨0,left_mem_Icc.mpr zero_le_one⟩,x) = x.val) ∧
    (∀ x, H (⟨1,right_mem_Icc.mpr zero_le_one⟩,x) ∈ S) ∧
    (∀ t x, x.val ∈ S → H (t,x) = x.val)

theorem retracts_onto_circle {D : ℝ} (hD : 1 < D) (f : Space D) :
    RetractsOntoCircle f := by
  obtain ⟨m,hm,hf⟩ := turn_ge_two f.hyp hD
  obtain ⟨a,n,g,hu,hl⟩ := existence_model D hD m hm
  let p := (m:ℝ)*(2*π)
  have hp : ∃ k : ℤ, p = k*(2*π) := ⟨m,rfl⟩
  obtain ⟨γ,hc,hγ⟩ := target_circle hD hp g hu hl
  have ht (x : connectedComponent f) : turn D x.val.fn = p :=
    ((mem_iff_turn hD f x.val).mp x.property).symm.trans hf
  let X := Icc (0:ℝ) 1 × (connectedComponent f)
  let v (q : X) : ℝ := q.1.val
  let F (q : X) := q.2.val.fn
  have hY (q : X) : Hyper D (F q) := q.2.val.hyp
  have hR (q : X) := Deform.deform_hyper hD hp g q.1.property (hY q) (ht q.2)
  let H : X → Space D := fun q => ⟨Deform.deform D a n (v q) (F q),(hR q).1⟩
  refine ⟨range γ,?_,hc,H,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    rw [mem_iff_turn hD, hf, hγ]
    exact ((g.shift_valid s).phase hD).turn_eq
      ((g.shift_valid s).rebuild_hyper hD hp) |>.symm
  · apply family_to_space
    have hc' : Continuous (fun q : X => q.2.val) := continuous_subtype_val.comp continuous_snd
    exact Deform.family_deform hD hp g (continuous_subtype_val.comp continuous_fst)
      (fun q => q.1.property) (family_space hc') hY (fun q => ht q.2)
  · intro q
    rw [mem_iff_turn hD, hf]
    exact (hR q).2.symm
  · intro x
    exact Space.ext (Deform.deform_start D a n x.val.fn)
  · intro x
    obtain ⟨u,l,h,he⟩ := x.val.hyp.to_data hD
    rw [ht x] at h
    refine ⟨invFun u 0, Space.ext ?_⟩
    change (γ _).fn = Deform.deform D a n 1 x.val.fn
    rw [hγ,← he,Deform.deform_end hD hp h g]
    rfl
  · intro t x hx
    obtain ⟨s,hs⟩ := hx
    apply Space.ext
    change Deform.deform D a n t.val x.val.fn = x.val.fn
    rw [← hs,hγ]
    exact Deform.deform_fixed hD hp g t.property s

#print axioms retracts_onto_circle
end ArnoldHyper
