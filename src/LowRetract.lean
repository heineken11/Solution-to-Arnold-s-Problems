import LowDeform
import LowGrid
import LowTwo
import LowIndex

/-! # Strong deformation retraction onto a circle for negative degree with zeros -/
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ}

theorem negative_retract (hd : D < 0) (f : Space D) (hn : turn D f.fn ≠ 0) :
    RetractsOntoCircle f := by
  obtain ⟨m,hm,hf⟩ := negative_turn_form hd f hn
  obtain ⟨γ,hc,hγ,hg⟩ := regular_circle hd hm
  let X := Icc (0:ℝ) 1 × (connectedComponent f)
  let w (s : X) := s.2.val
  let a (s : X) := s.1.val
  have hw : Continuous w := continuous_subtype_val.comp continuous_snd
  have ha : Continuous a := continuous_subtype_val.comp continuous_fst
  have ht (x : connectedComponent f) : turn D x.val.fn = -((m:ℝ)*(2*π)) :=
    (turn_equal f x.val x.property).symm.trans hf
  have hex (x : connectedComponent f) : ∃ u, RootLabel D m x.val u := by
    obtain ⟨U,_,hs,u,h,_⟩ := local_labels hd hm x.val (ht x)
    exact ⟨u x.val,h _ hs⟩
  obtain ⟨H,K,hH,hK,he⟩ := continuous_deformations hd hm hw (fun s => ht s.2) ha
    (fun s => s.1.property)
  refine circle_by_two_paths f (range γ) hc H K hH hK ?_ ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨u,hu⟩ := hex x
    exact Space.ext ((he (0,x) u hu).1.trans (fixedBlend_zero D _ _))
  · intro x
    obtain ⟨u,hu⟩ := hex x
    apply Space.ext
    change (H (1,x)).fn = (K (0,x)).fn
    rw [(he (1,x) u hu).1, (he (0,x) u hu).2]
    change fixedBlend D 1 x.val.fn (signedProduct m u) = signedProduct m (straight m u 0)
    rw [straight_zero, fixedBlend_one hd.ne (hu.coincide hm) (hu.positive hd hm)]
  · intro x
    obtain ⟨u,hu⟩ := hex x
    refine ⟨y0 m u, Space.ext ?_⟩
    change (γ (y0 m u)).fn = (K (1,x)).fn
    rw [hγ,(he (1,x) u hu).2]
    exact congrArg (signedProduct m) (funext (straight_one m u)).symm
  · rintro t x ⟨b,hb⟩
    have hu : RootLabel D m x.val (fun i : ℤ => b + i*π/m) := hb ▸ hg b
    apply Space.ext
    rw [(he (t,x) _ hu).1, ← hγ, hb]
    exact fixedBlend_self _ _ x.val.hyp
  · rintro t x ⟨b,hb⟩
    have hu : RootLabel D m x.val (fun i : ℤ => b + i*π/m) := hb ▸ hg b
    apply Space.ext
    rw [(he (t,x) _ hu).2, straight_grid hm, ← hγ, hb]

#print axioms negative_retract

/-- The homotopy type at all real degrees, including both sign components. -/
theorem component_shapes (D : ℝ) (f : Space D) :
    (crossIndex D f.fn = 1 → ContractibleSpace (connectedComponent f)) ∧
    (crossIndex D f.fn ≠ 1 → RetractsOntoCircle f) := by
  simp only [ne_eq, index_one_turn]
  constructor
  · intro h
    have hd : D ≠ 0 := by rintro rfl; exact no_zero_degree f.hyp
    have hD : D < 1 := by
      rcases lt_trichotomy D 1 with h'|rfl|h'
      · exact h'
      · exact (no_one_degree f.hyp).elim
      obtain ⟨m,hm,he⟩ := turn_ge_two f.hyp h'
      have hi : 0 < (m:ℝ) := by exact_mod_cast (show (0:ℤ) < m by omega)
      exact ((mul_pos hi (show 0 < 2*π by positivity)).ne (h.symm.trans he)).elim
    rcases sign_dichotomy f.hyp.sm.continuous ((low_zero_iff hd hD f.hyp).mp h) with hp|hp
    · rw [sign_component hd hD (c:=1) (Or.inl rfl) f (by simpa using hp)]
      exact sign_contractible hd hD (c:=1) (Or.inl rfl)
    · rw [sign_component hd hD (c:=-1) (Or.inr rfl) f (by simpa using hp)]
      exact sign_contractible hd hD (c:=-1) (Or.inr rfl)
  · intro h
    rcases lt_trichotomy D 1 with hD|rfl|hD
    · rcases lt_trichotomy D 0 with hd|rfl|hd
      · exact negative_retract hd f h
      · exact (no_zero_degree f.hyp).elim
      · exact (h (zero_free_turn hd.ne' hD f.hyp (f.hyp.no_root hd hD))).elim
    · exact (no_one_degree f.hyp).elim
    · exact retracts_onto_circle hD f

#print axioms component_shapes
end ArnoldHyper
