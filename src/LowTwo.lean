import HyperRetract
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Concatenation of two deformations preserving their common circular target. -/
open Real Set Function Filter Topology
open scoped unitInterval
noncomputable section
namespace ArnoldHyper

theorem circle_by_two_paths {D : ℝ} (f : Space D) (S : Set (Space D))
    (hc : Nonempty (Circle ≃ₜ S)) (H K : Icc (0:ℝ) 1 × (connectedComponent f) → Space D)
    (hH : Continuous H) (hK : Continuous K)
    (hstart : ∀ x, H (⟨0,left_mem_Icc.mpr zero_le_one⟩,x) = x.val)
    (hmid : ∀ x, H (⟨1,right_mem_Icc.mpr zero_le_one⟩,x) = K (⟨0,left_mem_Icc.mpr zero_le_one⟩,x))
    (hend : ∀ x, K (⟨1,right_mem_Icc.mpr zero_le_one⟩,x) ∈ S)
    (hfix : ∀ t x, x.val ∈ S → H (t,x) = x.val)
    (kfix : ∀ t x, x.val ∈ S → K (t,x) = x.val) : RetractsOntoCircle f := by
  let X := ↥(connectedComponent f)
  let A : C(X, Space D) := ⟨Subtype.val,continuous_subtype_val⟩
  let B : C(X, Space D) := ⟨fun x => K (0,x),hK.comp (continuous_const.prodMk continuous_id)⟩
  let C' : C(X, Space D) := ⟨fun x => K (1,x),hK.comp (continuous_const.prodMk continuous_id)⟩
  let F : A.Homotopy B := ⟨⟨H,hH⟩,hstart,hmid⟩
  let G : B.Homotopy C' := ⟨⟨K,hK⟩,fun _ => rfl,fun _ => rfl⟩
  let J := F.trans G
  have hm (p : I × X) : J p ∈ connectedComponent f := by
    obtain ⟨t,x⟩ := p
    have hh : Continuous (fun t : I => J (t,x)) :=
      J.continuous.comp (continuous_id.prodMk continuous_const)
    apply (connectedComponent_eq x.property).symm.subset
    exact (isPreconnected_range hh).subset_connectedComponent ⟨0,J.apply_zero x⟩ ⟨t,rfl⟩
  have hl (x : X) : J (1,x) ∈ S := by rw [J.apply_one]; exact hend x
  refine ⟨S,?_,hc,J,J.continuous,hm,J.apply_zero,hl,?_⟩
  · obtain ⟨e⟩ := hc
    let l (s : ℝ) : Space D := (e (Circle.exp s)).val
    have hcont : Continuous l :=
      continuous_subtype_val.comp (e.continuous.comp Circle.exp.continuous)
    have he : range l = S := by
      ext y
      constructor
      · rintro ⟨s,rfl⟩
        exact (e _).property
      · intro hy
        obtain ⟨z,hz⟩ := e.surjective ⟨y,hy⟩
        exact ⟨Complex.arg z, by simp only [l, Circle.exp_arg, hz]⟩
    have hs : IsPreconnected S := he ▸ isPreconnected_range hcont
    let x : X := ⟨f,mem_connectedComponent⟩
    rw [connectedComponent_eq (hm (1,x))]
    exact hs.subset_connectedComponent (hl x)
  · intro t x hx
    unfold J
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact hfix _ x hx
    · exact kfix _ x hx

#print axioms circle_by_two_paths
end ArnoldHyper
