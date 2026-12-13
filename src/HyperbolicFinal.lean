import HyperbolicPlane
import HyperRetract
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {hD : 1 < D}

/-- Every component of the original Cartesian function space admits
a strong deformation retraction onto a subspace homeomorphic to the circle. -/
theorem cartesian_retract (f : Plane D hD) :
  ∃ S : Set (Plane D hD), S ⊆ connectedComponent f ∧ Nonempty (Circle ≃ₜ S) ∧
   ∃ H : Icc (0:ℝ) 1 × (connectedComponent f) → Plane D hD, Continuous H ∧
    (∀ p, H p ∈ connectedComponent f) ∧
    (∀ x, H (⟨0,left_mem_Icc.mpr zero_le_one⟩,x) = x.val) ∧
    (∀ x, H (⟨1,right_mem_Icc.mpr zero_le_one⟩,x) ∈ S) ∧
    (∀ t x, x.val ∈ S → H (t,x) = x.val) := by
  let e := planeEquiv hD
  obtain ⟨S,hsub,⟨γ⟩,H,hc,hi,h0,h1,hfix⟩ := retracts_onto_circle hD (e f)
  let T := e ⁻¹' S
  let L : (connectedComponent f) → (connectedComponent (e f)) :=
    fun x => ⟨e x.val, e.continuous.mapsTo_connectedComponent f x.property⟩
  have hcL : Continuous L := (e.continuous.comp continuous_subtype_val).subtype_mk _
  let Y : Icc (0:ℝ) 1 × connectedComponent f → Plane D hD :=
    fun p => e.symm (H (p.1, L p.2))
  refine ⟨T,?_,?_,Y,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (component_restrict f x).mpr (hsub hx)
  · let E : S ≃ₜ T := {
      toFun := fun x => ⟨e.symm x, show e (e.symm x.val) ∈ S by
        rw [e.apply_symm_apply]
        exact x.property⟩
      invFun := fun x => ⟨e x,x.property⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply _)
      right_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      continuous_toFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.continuous.comp continuous_subtype_val).subtype_mk _ }
    exact ⟨γ.trans E⟩
  · exact e.symm.continuous.comp (hc.comp (continuous_fst.prodMk (hcL.comp continuous_snd)))
  · intro p
    apply (component_restrict f _).mpr
    change e (e.symm (H (p.1,L p.2))) ∈ connectedComponent (e f)
    rw [e.apply_symm_apply]
    exact hi _
  · intro x
    change e.symm (H (⟨0,left_mem_Icc.mpr zero_le_one⟩,L x)) = x.val
    rw [h0]
    exact e.symm_apply_apply _
  · intro x
    change e (e.symm (H (⟨1,right_mem_Icc.mpr zero_le_one⟩,L x))) ∈ S
    rw [e.apply_symm_apply]
    exact h1 _
  · intro t x hx
    change e.symm (H (t,L x)) = x.val
    rw [hfix t (L x) hx]
    exact e.symm_apply_apply _

#print axioms cartesian_retract
end ArnoldHyper
