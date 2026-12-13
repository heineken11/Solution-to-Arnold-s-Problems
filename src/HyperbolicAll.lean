import LowRetract
open Real Set Function Filter Topology
noncomputable section
namespace ArnoldHyper

/-! # The classification for the entire real degree range

The integer k is the signed winding number. Two classes have k = 0,
distinguished by the constant sign of the function. Every other admissible
integer specifies a single connected component. -/

/-- No index is admissible at degree 0 or 1. -/
def Allowed (D : ℝ) (k : ℤ) : Prop :=
  (1 < D ∧ 2 ≤ k) ∨ (0 < D ∧ D < 1 ∧ k = 0) ∨ (D < 0 ∧ k ≤ 0)

structure ClassData {D : ℝ} (f : Space D) (k : ℤ) : Prop where
  allowed : Allowed D k
  index : ∀ i, CartesianIndex (cartesian D f.fn) i ↔ i = 1 - (k:ℝ)/2
  count : ∀ s, (roots f.fn s).Finite ∧ (roots f.fn s).ncard = 2*k.natAbs
  point : k = 0 → ContractibleSpace (connectedComponent f)
  circle : k ≠ 0 → RetractsOntoCircle f

variable {D : ℝ} {k : ℤ}

private theorem class_intro (f : Space D) (ha : Allowed D k)
    (hi : ∀ i, CartesianIndex (cartesian D f.fn) i ↔ i = 1 - (k:ℝ)/2)
    (hr : ∀ s, (roots f.fn s).Finite ∧ (roots f.fn s).ncard = 2*k.natAbs) :
    ClassData f k := by
  obtain ⟨hp,hc⟩ := component_shapes D f
  have he : crossIndex D f.fn = 1 - (k:ℝ)/2 := (hi _).mp ((plane_index_all f _).mpr rfl)
  refine ⟨ha,hi,hr,fun h => hp ?_,fun h => hc ?_⟩
  · simp [he,h]
  · intro hn
    have hh : (k : ℝ) = 0 := by linarith
    exact h (by exact_mod_cast hh)

private theorem class_high (hd : 1 < D) (f : Plane D hd) (h : Label f k) :
    ClassData (restrictCircle f) k := by
  apply class_intro _ (Or.inl ⟨hd,h.1⟩)
  · intro i
    rw [show cartesian D (restrictCircle f).fn = f.fn from
      cartesian_angular hd f.hyp.origin f.hyp.homogeneous]
    exact h.2.1 _
  · intro s
    obtain ⟨hf,hr⟩ := h.2.2 s
    have := h.1
    exact ⟨hf,hr.trans (by omega)⟩

private theorem class_low (hD : D < 1) (f : Space D) {n : ℕ} (h : LowLabel f n) :
    ClassData f (-(n:ℤ)) := by
  apply class_intro
  · rcases lt_trichotomy D 0 with hd|rfl|hd
    · exact Or.inr (Or.inr ⟨hd,by omega⟩)
    · exact (no_zero_degree f.hyp).elim
    · have he := h.1.resolve_left hd.not_gt
      exact Or.inr (Or.inl ⟨hd,hD,by omega⟩)
  · intro i
    rw [h.2.1, Int.cast_neg,Int.cast_natCast, neg_div, sub_neg_eq_add]
  · simpa only [Int.natAbs_neg,Int.natAbs_natCast] using h.2.2

theorem class_unique (f : Space D) : ∃! k : ℤ, ClassData f k := by
  have h : ∃ k : ℤ, ClassData f k := by
    rcases lt_trichotomy D 1 with hD|rfl|hD
    · obtain ⟨m,hm,_⟩ := classified_low hD f
      exact ⟨_,class_low hD f hm⟩
    · exact (no_one_degree f.hyp).elim
    · obtain ⟨m,hm,_⟩ := classified (extendCircle hD f)
      exact ⟨m,by simpa only [restrict_extend] using class_high hD _ hm⟩
  obtain ⟨m,hm⟩ := h
  refine ⟨m,hm,fun k hk => ?_⟩
  have he := (hk.index _).mp ((hm.index _).mpr rfl)
  have he' : (k : ℝ) = m := by linarith
  exact_mod_cast he'

theorem class_signs (h : Allowed D 0) :
    ∃ f g : Space D, ClassData f 0 ∧ ClassData g 0 ∧
      (∀ x, 0 < f.fn x) ∧ (∀ x, g.fn x < 0) ∧ g ∉ connectedComponent f := by
  have h' : D ≠ 0 ∧ D < 1 := by
    rcases h with ⟨_,hn⟩|⟨hd,hD,_⟩|⟨hd,_⟩
    · omega
    · exact ⟨hd.ne',hD⟩
    · exact ⟨hd.ne,by linarith⟩
  obtain ⟨f,g,hf,hg,hrest⟩ := distinct_signs h'.1 h'.2
  exact ⟨f,g,by simpa using class_low h'.2 f hf,by simpa using class_low h'.2 g hg,hrest⟩

theorem class_realize (D : ℝ) (k : ℤ) :
    Allowed D k ↔ ∃ f : Space D, ClassData f k := by
  refine ⟨fun h => ?_,fun ⟨_,hf⟩ => hf.allowed⟩
  by_cases hk : k = 0
  · subst k
    obtain ⟨f,_,hf,_⟩ := class_signs h
    exact ⟨f,hf⟩
  rcases h with ⟨hd,hm⟩|⟨_,_,hm⟩|⟨hd,hm⟩
  · obtain ⟨f,hf⟩ := realize_label D hd k hm
    exact ⟨_,class_high hd f hf⟩
  · contradiction
  · obtain ⟨f,hf⟩ := realize_low_label hd (m:=(-k).toNat) (by omega)
    have hh := class_low (by linarith : D < 1) f hf
    rw [show -(((-k).toNat):ℤ) = k by omega] at hh
    exact ⟨f,hh⟩

theorem class_component (f g : Space D) :
    g ∈ connectedComponent f ↔ ∃ k : ℤ, ClassData f k ∧ ClassData g k ∧
      (k = 0 → ((∀ x, 0 < f.fn x) ∧ (∀ x, 0 < g.fn x)) ∨
                ((∀ x, f.fn x < 0) ∧ (∀ x, g.fn x < 0))) := by
  rw [arnold_2001_3a]
  constructor
  · rintro ⟨i,hi,hj,hs⟩
    obtain ⟨k,hk,_⟩ := class_unique f
    obtain ⟨l,hl,_⟩ := class_unique g
    have h1 := (hk.index i).mp hi
    have h2 := (hl.index i).mp hj
    have he : (l:ℝ) = k := by linarith
    have : l = k := by exact_mod_cast he
    subst l
    exact ⟨k,hk,hl,fun h => hs (by simpa [h] using h1)⟩
  · rintro ⟨k,hk,hl,hs⟩
    refine ⟨_,(hk.index _).mpr rfl,(hl.index _).mpr rfl,fun h => hs ?_⟩
    have he : (k:ℝ) = 0 := by linarith
    exact_mod_cast he

/-- All-real-degree form of Theorem 3. This includes the Hessian null-line
index, the zero count, the homotopy type, existence at every permitted label,
and the exact connected-component criterion. -/
theorem full_classification (D : ℝ) :
    (∀ f : Space D, ∃! k : ℤ, ClassData f k) ∧
    (∀ k : ℤ, Allowed D k ↔ ∃ f : Space D, ClassData f k) ∧
    (∀ f g : Space D, g ∈ connectedComponent f ↔
      ∃ k : ℤ, ClassData f k ∧ ClassData g k ∧
        (k = 0 → ((∀ x, 0 < f.fn x) ∧ (∀ x, 0 < g.fn x)) ∨
                  ((∀ x, f.fn x < 0) ∧ (∀ x, g.fn x < 0)))) ∧
    (Allowed D 0 → ∃ f g : Space D, ClassData f 0 ∧ ClassData g 0 ∧
      (∀ x, 0 < f.fn x) ∧ (∀ x, g.fn x < 0) ∧ g ∉ connectedComponent f) :=
  ⟨class_unique,class_realize D,class_component,class_signs⟩

#print axioms full_classification
end ArnoldHyper
