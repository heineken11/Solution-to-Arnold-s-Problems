import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic

/-! A uniform inverse theorem on a family of affine subspaces.
Strict differentiability at the common base point gives the same error bound
throughout one neighborhood, independently of the chosen closed subspace. -/
noncomputable section
namespace ArnoldGerms.Disk
open Filter Topology Set
open scoped NNReal Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def SliceInverse (F : E → E) (x : E) (W : Submodule ℂ E) : Prop :=
  ∃ e : OpenPartialHomeomorph W W, 0 ∈ e.source ∧
    ∀ v ∈ e.source, F (x + (v:E)) = F x + (e v : E)

theorem slice_inverse (F : E → E) (x : E) (W : Submodule ℂ E) [CompleteSpace W]
    (s : Set W) (hs : IsOpen s) (h0 : 0 ∈ s)
    (hm : ∀ v ∈ s, F (x+(v:E)) - F x ∈ W)
    (hc : ∀ v ∈ s, ∀ w ∈ s, ‖F (x+(v:E)) - F (x+(w:E)) - ((v:E)-(w:E))‖ ≤
      (3/4:ℝ)*‖(v:E)-(w:E)‖) : SliceInverse F x W := by
  let g : W → W := fun v => if h : v ∈ s then ⟨_,hm v h⟩ else 0
  have he (v : W) (hv : v ∈ s) : (g v : E) = F (x+(v:E)) - F x := by simp [g,hv]
  let L := ContinuousLinearEquiv.refl ℂ W
  have ha : ApproximatesLinearOn g (L : W →L[ℂ] W) s (3/4 : ℝ≥0) := by
    intro v hv w hw
    change ‖(g v : E) - (g w : E) - ((v:E)-(w:E))‖ ≤ ((↑(3/4 : ℝ≥0)):ℝ)*‖(v:E)-(w:E)‖
    rw [he v hv,he w hw,sub_sub_sub_cancel_right]
    simpa using hc v hv w hw
  have hl : Subsingleton W ∨ (3/4:ℝ≥0) < ‖(L.symm : W →L[ℂ] W)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial W with h|h
    · exact Or.inl h
    right
    change (3/4 : ℝ≥0) < ‖ContinuousLinearMap.id ℂ W‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id, inv_one]
    norm_num
  refine ⟨ha.toOpenPartialHomeomorph g s hl hs,h0,?_⟩
  intro v hv
  change _ = _ + (g v : E)
  rw [he v hv,add_sub_cancel]

theorem uniform_slice {F : E → E} {z : E} (hf : AnalyticAt ℂ F z)
    (V : ℕ → Submodule ℂ E) [∀ r, CompleteSpace (V r)] (d : ℕ)
    (hmono : ∀ r, d < r → V r ≤ V 1)
    (hc : ∀ r, d < r → ∀ v ∈ V r, ‖fderiv ℂ F z v - v‖ ≤ (1/2:ℝ)*‖v‖)
    (hp : ∀ᶠ p : E × E in 𝓝 (z,z), p.1-z ∈ V 1 → p.2-z ∈ V 1 →
      ∀ r, p.1-p.2 ∈ V r → F p.1 - F p.2 ∈ V r) :
    ∃ U ∈ 𝓝 z, IsOpen U ∧ ∀ x ∈ U, x-z ∈ V 1 → ∀ r, d < r → SliceInverse F x (V r) := by
  obtain ⟨s,hs,hh⟩ := hf.hasStrictFDerivAt.approximates_deriv_on_nhds
    (c:=(1/4:ℝ≥0)) (Or.inr (by norm_num))
  rw [nhds_prod_eq, Filter.Eventually, mem_prod_same_iff] at hp
  obtain ⟨t,ht,ht'⟩ := hp
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  refine ⟨U,ho.mem_nhds hz,ho,?_⟩
  intro x hx hx' r hr
  let S := (fun v : V r => x + (v:E)) ⁻¹' U
  have hS : IsOpen S := ho.preimage (by fun_prop)
  refine slice_inverse F x (V r) S hS (by simpa [S]) ?_ ?_
  · intro v hv
    have hh' : x+(v:E)-z ∈ V 1 := by
      rw [add_sub_right_comm]
      exact (V 1).add_mem hx' (hmono r hr v.property)
    exact ht' (mk_mem_prod (hU hv).2 (hU hx).2) hh' hx' r (by simp)
  · intro v hv w hw
    have h₁ := hh _ (hU hv).1 _ (hU hw).1
    rw [add_sub_add_left_eq_sub] at h₁
    have h₂ := hc r hr _ ((V r).sub_mem v.property w.property)
    have h₃ := norm_sub_le_norm_sub_add_norm_sub
      (F (x+(v:E))-F (x+(w:E))) (fderiv ℂ F z ((v:E)-(w:E))) ((v:E)-(w:E))
    norm_num at h₁
    rw [← map_sub] at h₁
    linarith

#print axioms uniform_slice
end ArnoldGerms.Disk
