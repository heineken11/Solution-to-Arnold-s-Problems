import HyperMeanFamily

/-! A strong deformation retraction onto the mean-aligned exponential circle. -/
noncomputable section
namespace ArnoldHyper
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff
namespace MeanAlign
open Deform (logR logR_eq)
variable {D c p t : ℝ} {u l : ℝ → ℝ} {F : ℝ → ℝ}

theorem coord_regular (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π)) (hp0 : p ≠ 0)
    (h : Data D p u l) (g : Data D p (ExpModel.u D c) (ExpModel.L D c))
    (ht : t ∈ Icc (0:ℝ) 1) :
    (∀ x, 0 < deriv (coord D c p t (rebuild D u l)) x) ∧
     Bijective (coord D c p t (rebuild D u l)) := by
  rw [coord_formula hD hp hp0 h g]
  have hg := h.blend_valid (aligned_valid g u) ht
  change (∀ x, 0 < deriv (blend t u (aligned D c p u) ∘ invFun u) x) ∧ _
  refine ⟨?_, hg.bij.comp ⟨(rightInverse_invFun h.bij.2).injective, invFun_surjective h.bij.1⟩⟩
  intro x
  have hi := (inv_facts h.smu h.pos h.bij).2 x
  rw [((diff hg.smu _).comp x hi).deriv]
  exact mul_pos (hg.pos _) (inv_pos.mpr (h.pos _))

theorem deform_formula (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π)) (hp0 : p ≠ 0)
    (h : Data D p u l) (g : Data D p (ExpModel.u D c) (ExpModel.L D c))
    (ht : t ∈ Icc (0:ℝ) 1) :
    deform D c p t (rebuild D u l) =
      rebuild D (blend t u (aligned D c p u)) (blend t l (ExpModel.L D c)) := by
  have hg := h.blend_valid (aligned_valid g u) ht
  have hb : Bijective (blend t u (aligned D c p u)) := hg.bij
  have hc := (coord_regular hD hp hp0 h g ht).2
  ext y
  obtain ⟨s,rfl⟩ := hb.2 y
  have h1 : invFun (coord D c p t (rebuild D u l)) (blend t u (aligned D c p u) s) =
      u s := by
    apply hc.1
    rw [invFun_eq (hc.2 _),coord_formula hD hp hp0 h g,comp_apply,leftInverse_invFun h.bij.1]
  have h2 := h.phase hD
  have h3 : aim D c (rebuild D u l) (u s) = ExpModel.L D c s := by
    rw [aim_eq h2,leftInverse_invFun h.bij.1]
  have h4 : logR D (rebuild D u l) (u s) = l s := by
    rw [logR_eq h2,comp_apply,leftInverse_invFun h.bij.1]
  rw [deform, h1,value,h3,h4,rebuild,rebuild,leftInverse_invFun h.bij.1,
    leftInverse_invFun hb.1,blend,show (1-t)*l s + t*ExpModel.L D c s =
      l s + t*(ExpModel.L D c s - l s) by ring,Real.exp_add]
  ring

theorem deform_start (D c p : ℝ) (F : ℝ → ℝ) : deform D c p 0 F = F := by
  have hc : coord D c p 0 F = id := by ext x; simp [coord]
  ext x
  have he : invFun (id : ℝ → ℝ) x = x := leftInverse_invFun injective_id x
  simp [deform,hc,value,he]

theorem deform_end (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π)) (hp0 : p ≠ 0)
    (h : Data D p u l) (g : Data D p (ExpModel.u D c) (ExpModel.L D c)) :
    deform D c p 1 (rebuild D u l) = rebuild D (aligned D c p u) (ExpModel.L D c) := by
  rw [deform_formula hD hp hp0 h g (right_mem_Icc.mpr zero_le_one)]
  have hb (v w : ℝ → ℝ) : blend 1 v w = w := by ext x; simp [blend]
  rw [hb,hb]

theorem deform_fixed (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π)) (hp0 : p ≠ 0)
    (g : Data D p (ExpModel.u D c) (ExpModel.L D c)) (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) :
    deform D c p t (rebuild D (shift (ExpModel.u D c) s) (ExpModel.L D c)) =
      rebuild D (shift (ExpModel.u D c) s) (ExpModel.L D c) := by
  have hu := g.shift_valid s
  have hb (v : ℝ → ℝ) : blend t v v = v := by ext x; unfold blend; ring
  rw [deform_formula hD hp hp0 hu g ht, aligned_fixed D c hp0, hb, hb]

theorem deform_hyper (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π)) (hp0 : p ≠ 0)
    (g : Data D p (ExpModel.u D c) (ExpModel.L D c)) (ht : t ∈ Icc (0:ℝ) 1)
    (hf : Hyper D F) (hF : turn D F = p) :
    Hyper D (deform D c p t F) ∧ turn D (deform D c p t F) = p := by
  obtain ⟨u,l,h,rfl'⟩ := hf.to_data hD
  rw [hF] at h
  rw [← rfl', deform_formula hD hp hp0 h g ht]
  have hh := h.blend_valid (aligned_valid g u) ht
  have hy := hh.rebuild_hyper hD hp
  exact ⟨hy,(hh.phase hD).turn_eq hy⟩

theorem family_deform {X : Type} [TopologicalSpace X] {f : X → ℝ → ℝ} {v : X → ℝ}
    (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π)) (hp0 : p ≠ 0)
    (g : Data D p (ExpModel.u D c) (ExpModel.L D c))
    (ht : Continuous v) (hv : ∀ x, v x ∈ Icc (0:ℝ) 1)
    (hf : Family f) (hy : ∀ x, Hyper D (f x)) (hF : ∀ x, turn D (f x) = p) :
    Family (fun x => deform D c p (v x) (f x)) := by
  have hh (x : X) : (∀ y, 0 < deriv (coord D c p (v x) (f x)) y) ∧
      Bijective (coord D c p (v x) (f x)) := by
    obtain ⟨u,l,h,he⟩ := (hy x).to_data hD
    rw [hF x] at h
    rw [← he]
    exact coord_regular hD hp hp0 h g (hv x)
  exact (value_fam hD hf hy ht c).comp
    ((coord_fam hD hf hy ht c p).inverse (fun x => (hh x).1) (fun x => (hh x).2))

end MeanAlign

/-- The path uses the mean of u(s)-s/m as its translation parameter.
For any choice of phase lift this has the explicit interpolation formula
in MeanAlign.deform_formula, with the offset identified by MeanAlign.offset_eq. -/
theorem retracts_exponential {D : ℝ} (hD : 1 < D) (f : Space D) :
    RetractsOntoCircle f := by
  obtain ⟨m,hm,hf⟩ := turn_ge_two f.hyp hD
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨c,hc,_⟩ := ExpModel.choose_coeff hD hm'
  have g := ExpModel.data hD hm hc
  let p := (m:ℝ)*(2*π)
  have hp0 : p ≠ 0 := mul_ne_zero (by linarith) (by positivity)
  have hu (s : ℝ) : ExpModel.u D c (s+2*π) = ExpModel.u D c s + 2*π/m := by
    have hh := (ExpModel.p_per hD c).nsmul 2 s
    rw [two_nsmul,← two_mul] at hh
    rw [ExpModel.u,ExpModel.u,hh,hc]
    ring
  have hl : Periodic (ExpModel.L D c) (2*π) := by
    simpa only [two_nsmul,two_mul] using (ExpModel.L_per D c).nsmul 2
  have hp : ∃ k : ℤ, p = k*(2*π) := ⟨m,rfl⟩
  obtain ⟨γ,hc,hγ⟩ := target_circle hD hp g hu hl
  have ht (x : connectedComponent f) : turn D x.val.fn = p :=
    ((mem_iff_turn hD f x.val).mp x.property).symm.trans hf
  let X := Icc (0:ℝ) 1 × (connectedComponent f)
  let v (q : X) : ℝ := q.1.val
  let F (q : X) := q.2.val.fn
  have hY (q : X) : Hyper D (F q) := q.2.val.hyp
  have hR (q : X) := MeanAlign.deform_hyper hD hp hp0 g q.1.property (hY q) (ht q.2)
  let H : X → Space D := fun q => ⟨MeanAlign.deform D c p (v q) (F q),(hR q).1⟩
  refine ⟨range γ,?_,hc,H,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    rw [mem_iff_turn hD, hf, hγ]
    exact ((g.shift_valid s).phase hD).turn_eq
      ((g.shift_valid s).rebuild_hyper hD hp) |>.symm
  · apply family_to_space
    have hc' : Continuous (fun q : X => q.2.val) := continuous_subtype_val.comp continuous_snd
    exact MeanAlign.family_deform hD hp hp0 g (continuous_subtype_val.comp continuous_fst)
      (fun q => q.1.property) (family_space hc') hY (fun q => ht q.2)
  · intro q
    rw [mem_iff_turn hD, hf]
    exact (hR q).2.symm
  · intro x
    exact Space.ext (MeanAlign.deform_start D c p x.val.fn)
  · intro x
    obtain ⟨u,l,h,he⟩ := x.val.hyp.to_data hD
    rw [ht x] at h
    refine ⟨invFun (ExpModel.u D c) (-MeanAlign.offset D c p u), Space.ext ?_⟩
    change (γ _).fn = MeanAlign.deform D c p 1 x.val.fn
    rw [hγ,← he,MeanAlign.deform_end hD hp hp0 h g,MeanAlign.aligned_shift g]
  · intro t x hx
    obtain ⟨s,hs⟩ := hx
    apply Space.ext
    change MeanAlign.deform D c p t.val x.val.fn = x.val.fn
    rw [← hs,hγ]
    exact MeanAlign.deform_fixed hD hp hp0 g t.property s


#print axioms MeanAlign.deform_formula
#print axioms MeanAlign.family_deform
#print axioms retracts_exponential
end ArnoldHyper
