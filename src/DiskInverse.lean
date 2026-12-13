import DiskSlice
import DiskEstimate
import DiskPreserve

/-! Local inversion of the cancellation operator with prescribed lower jets. -/
noncomputable section
namespace ArnoldGerms.Disk
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem SliceInverse.id (x : E) (W : Submodule ℂ E) : SliceInverse (fun y => y) x W :=
  ⟨OpenPartialHomeomorph.refl W,Set.mem_univ _,fun _ _ => rfl⟩

theorem SliceInverse.comp {F G : E → E} {x : E} {W : Submodule ℂ E}
    (hg : SliceInverse G (F x) W) (hf : SliceInverse F x W) :
    SliceInverse (G ∘ F) x W := by
  obtain ⟨e,he,he'⟩ := hf
  obtain ⟨d,hd,hd'⟩ := hg
  have he0 : e 0 = 0 := by
    have hh := he' 0 he
    rw [Submodule.coe_zero,add_zero] at hh
    exact Subtype.ext (add_left_cancel ((add_zero (F x)).trans hh).symm)
  refine ⟨e.trans d,⟨he,by change e 0 ∈ d.source; rwa [he0]⟩,?_⟩
  intro v hv
  change G (F (x+(v:E))) = G (F x) + (d (e v) : E)
  rw [he' v hv.1,hd' (e v) hv.2]

/-- On one open neighborhood of the identity, the operator is analytic
and locally invertible along every affine fiber whose order exceeds d. -/
theorem inverse_near (d : ℕ) :
    ∃ U ∈ 𝓝 Z, IsOpen U ∧ ∀ G ∈ U, AnalyticAt ℂ (psi (2^d)) G ∧
    (∀ i ≤ 2^d, ‖psi i G‖ < 3/2) ∧ (G-Z ∈ V 1 → ∀ r, d < r → SliceInverse (psi (2^d)) G (V r)) := by
  obtain ⟨S,hs,_,hi⟩ := uniform_slice (psi_analytic (2^d)) V d
    (fun _ hr => V_mono (by omega)) (fun _ hr => psi_half hr) (psi_preserve _)
  have both := ((psi_analytic (2^d)).eventually_analyticAt).and (psi_uniform (2^d))
  obtain ⟨U,hu,ho,hz⟩ := mem_nhds_iff.mp (inter_mem hs both)
  exact ⟨U,ho.mem_nhds hz,ho,fun G hG => ⟨(hu hG).2.1,(hu hG).2.2,hi G (hu hG).1⟩⟩

#print axioms SliceInverse.comp
#print axioms inverse_near
end ArnoldGerms.Disk
