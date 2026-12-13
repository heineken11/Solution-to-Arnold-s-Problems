import HyperbolicFinal
import LowClass
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {m : ℕ}

/-! Classification for all real degrees. The function space is given in its
angular model, with the C∞ topology of convergence of all angular derivatives.
The null directions and the sign of the Hessian determinant are evaluated
using real Fréchet derivatives of the homogeneous extension on the plane. -/

theorem plane_conditions (D : ℝ) (F : ℝ → ℝ) :
    Hyper D F ↔ ContDiff ℝ ∞ F ∧ Periodic F (2*π) ∧
      (∀ z : ℂ, z ≠ 0 → hessianDet (cartesian D F) z < 0) := by
  constructor
  · intro h
    exact ⟨h.sm,h.per,(hessian_neg_iff D h.sm h.per).mpr h.neg⟩
  · rintro ⟨hs,hp,hn⟩
    exact ⟨hs,hp,(hessian_neg_iff D hs hp).mp hn⟩

theorem plane_index_all (f : Space D) (i : ℝ) :
    CartesianIndex (cartesian D f.fn) i ↔ i = crossIndex D f.fn := by
  rw [← index_iff f.hyp]
  simp only [CartesianIndex,IsIndex,directional_Hessian f.hyp.sm f.hyp.per,nullQ]

theorem index_one_turn (f : Space D) : crossIndex D f.fn = 1 ↔ turn D f.fn = 0 := by
  simp [crossIndex, Real.pi_ne_zero]

/-- At every degree the index is a complete invariant, with precisely the
sign ambiguity at index one. -/
theorem arnold_2001_3a (D : ℝ) (f g : Space D) :
    g ∈ connectedComponent f ↔
      ∃ i, CartesianIndex (cartesian D f.fn) i ∧ CartesianIndex (cartesian D g.fn) i ∧
        (i = 1 → ((∀ x, 0 < f.fn x) ∧ (∀ x, 0 < g.fn x)) ∨
          ((∀ x, f.fn x < 0) ∧ (∀ x, g.fn x < 0))) := by
  have he : crossIndex D f.fn = crossIndex D g.fn ↔ turn D f.fn = turn D g.fn := by
    unfold crossIndex
    rw [sub_right_inj,div_left_inj' (by positivity : 4*π ≠ 0)]
  simp only [plane_index_all, exists_eq_left,index_one_turn,he]
  rcases lt_trichotomy D 1 with h|rfl|h
  · by_cases hd : D = 0
    · subst D; exact (no_zero_degree f.hyp).elim
    exact low_classification hd h f g
  · exact (no_one_degree f.hyp).elim
  · rw [mem_iff_turn h]
    obtain ⟨_,_,p⟩ := f.hyp.phase
    have hh := p.large_period f.hyp h
    exact ⟨fun hfg => ⟨hfg,fun h0 => by exfalso; linarith [Real.pi_pos]⟩,And.left⟩

/-- At low degree m counts the pairs of roots. At m = 0 the sign
distinguishes the two components. -/
def LowLabel (f : Space D) (m : ℕ) : Prop :=
  (D < 0 ∨ m = 0) ∧ (∀ i, CartesianIndex (cartesian D f.fn) i ↔ i = 1 + (m:ℝ)/2) ∧
    ∀ s, (roots f.fn s).Finite ∧ (roots f.fn s).ncard = 2*m

theorem low_label_of_turn (hD : D < 1) (f : Space D)
    (ht : turn D f.fn = -((m:ℝ)*(2*π))) : LowLabel f m := by
  have hd : D ≠ 0 := by rintro rfl; exact no_zero_degree f.hyp
  have hzero (h : 0 < D) : m = 0 := by
    have he := zero_free_turn hd hD f.hyp (f.hyp.no_root h hD)
    rw [ht,neg_eq_zero,mul_eq_zero] at he
    exact_mod_cast he.resolve_right (by positivity)
  refine ⟨hd.lt_or_gt.imp_right hzero,?_,?_⟩
  · intro i
    rw [plane_index_all,crossIndex,ht]
    have he : -((m:ℝ)*(2*π))/(4*π) = -(m:ℝ)/2 := by field_simp; ring
    rw [he]; ring_nf
  · intro s
    by_cases hm : m = 0
    · have h0 : turn D f.fn = 0 := by simp [ht,hm]
      have hn := (low_zero_iff hd hD f.hyp).mp h0
      have he : roots f.fn s = ∅ := by ext x; simp [roots,hn x]
      simp [he,hm]
    have hneg : D < 0 := hd.lt_or_gt.resolve_right (fun h => hm (hzero h))
    have hc : (roots f.fn s).ncard = 2*m := by
      have hh := count_roots_negative f.hyp hneg (m:=m) (by exact_mod_cast ht) s
      rw [hh]
      omega
    exact ⟨Set.finite_of_ncard_pos (by rw [hc]; omega),hc⟩

theorem classified_low (hD : D < 1) (f : Space D) : ∃! m, LowLabel f m := by
  have h : ∃ m : ℕ, turn D f.fn = -((m:ℝ)*(2*π)) := by
    by_cases h0 : turn D f.fn = 0
    · exact ⟨0,by simp [h0]⟩
    have hd : D < 0 := by
      rcases lt_trichotomy D 0 with h|rfl|h
      · exact h
      · exact (no_zero_degree f.hyp).elim
      · exact (h0 (zero_free_turn h.ne' hD f.hyp (f.hyp.no_root h hD))).elim
    obtain ⟨m,_,he⟩ := negative_turn_form hd f h0
    exact ⟨m,he⟩
  obtain ⟨m,hm⟩ := h
  have hl := low_label_of_turn hD f hm
  refine ⟨m,hl,fun n hn => ?_⟩
  have h1 := (hl.2.2 0).2
  have h2 := (hn.2.2 0).2
  omega

theorem realize_low_label (hd : D < 0) (hm : 0 < m) :
    ∃ f : Space D, LowLabel f m := by
  obtain ⟨f,hf⟩ := negative_degrees_realize hd (m:=m) (by omega)
  refine ⟨f, low_label_of_turn (by linarith) f ?_⟩
  rw [hf,neg_mul]
  simp

theorem distinct_signs (hd : D ≠ 0) (hD : D < 1) :
    ∃ f g : Space D, LowLabel f 0 ∧ LowLabel g 0 ∧
      (∀ x, 0 < f.fn x) ∧ (∀ x, g.fn x < 0) ∧ g ∉ connectedComponent f := by
  let f : Space D := ⟨fun _ => 1,const_positive hd hD⟩
  let g : Space D := ⟨fun _ => -1,(const_positive hd hD).negate⟩
  refine ⟨f,g,low_label_of_turn hD _ (by simp [f,const_zero_turn]),
    low_label_of_turn hD _ (by simp [g,const_zero_turn]),fun _ => one_pos,
    fun _ => neg_one_lt_zero,?_⟩
  rw [zero_free_component hd hD f g (fun _ => one_ne_zero)]
  simp [f,g]

#print axioms arnold_2001_3a
#print axioms classified_low
#print axioms realize_low_label
#print axioms distinct_signs
end ArnoldHyper
