import TubeRelations
import TubePatches
import TubeUpperBridge

/-! Exact minimum degree in the volume variable in every dimension
(2h+3)+2d. The lower bound needs only one orientation, while the
upper bound works for the two cut volumes simultaneously. -/
noncomputable section
namespace Arnold1987.AllDims
open MeasureTheory MvPolynomial
variable {h d : ℕ} {e : ℝ}

def Relation (e : ℝ) (allCuts both : Bool) (Q : RawHD h d) : Prop :=
  ∀ (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c : ℝ),
    0 < normAll p q b → (allCuts = true ∨ Cross e p q b c) →
    ∀ z, (z = cutAll e p q b c ∨ both = true ∧ z = upperAll e p q b c) →
      eval (vec p q b c z) Q = 0

def degrees (h d : ℕ) (e : ℝ) (allCuts both : Bool) : Set ℕ :=
  {n | ∃ Q : RawHD h d, Q ≠ 0 ∧ Relation e allCuts both Q ∧ degreeOf (.inl 2) Q = n}

theorem lower_actual (P : Caps h d e) (hd : 0 < d) (he : 0 < e) (he1 : e < 1)
    (allCuts both : Bool) (Q : RawHD h d) (hn : Q ≠ 0) (hq : Relation e allCuts both Q) :
    (if allCuts then 14 else 12) ≤ degreeOf (.inl 2) Q := by
  have hnC (a : ℝ) : mass h d e (-a) = -mass h d e a := by
    simp [mass, (show Odd (2*h+1) from ⟨h,rfl⟩).neg_pow]
  have patch := patches he he1 P.M P.T (mass h d e) (P.high hd he he1) (P.total hd he he1)
    hnC Q allCuts
  have hpatch : ∀ i : Fin 14, allCuts = true ∨ i.val < 12 →
      BranchPatch (2*h+1) Q (rows P.M P.T (mass h d e) i) := by
    apply patch
    intro p q b c z hw ha hc hz
    refine hq p q b c hw (hc.imp_right (support_iff hd he he1 p q b c hw).mpr) z (.inl ?_)
    exact mul_left_cancel₀ (pow_ne_zero _ ha.ne') (hz.trans (P.cut he he1 p q b c hw ha).symm)
  cases allCuts
  · let ι : Fin 12 → Fin 14 := Fin.castLE (by decide)
    exact lower hd (2*h+1) Q hn (fun i => rows P.M P.T (mass h d e) (ι i))
      (fun i => P.row_poly (ι i))
      (fun i j hij => P.distinct hd he he1 _ _
        (fun h => hij (Fin.ext (congrArg (fun x : Fin 14 => x.val) h))))
      (fun i => hpatch (ι i) (.inr i.isLt))
  · exact lower hd (2*h+1) Q hn _ P.row_poly (P.distinct hd he he1)
      (fun i => hpatch i (.inl rfl))

theorem upper_actual (P : Caps h d e) (hd : 0 < d) (he : 0 < e) (he1 : e < 1)
    (allCuts both : Bool) :
    ∃ Q : RawHD h d, Q ≠ 0 ∧ Relation e allCuts both Q ∧
      degreeOf (.inl 2) Q ≤ if allCuts then 14 else 12 := by
  cases allCuts
  · obtain ⟨Q,hn,hq,hQ⟩ := upper_inside_real P hd he he1 (P.symT hd he he1)
    refine ⟨Q,hn,?_,hq⟩
    intro p q b c hw hc z hz
    exact hQ p q b c hw (hc.resolve_left (by decide)) z (hz.imp_right And.right)
  · obtain ⟨Q,hn,hq,hQ⟩ := upper_all_real P he he1 (P.symT hd he he1) (P.total hd he he1)
    refine ⟨Q,hn,?_,hq⟩
    intro p q b c hw _ z hz
    exact hQ p q b c hw z (hz.imp_right And.right)

theorem minimum_degree (h : ℕ) (hd : 0 < d) (he : 0 < e) (he1 : e < 1)
    (allCuts both : Bool) :
    IsLeast (degrees h d e allCuts both) (if allCuts then 14 else 12) := by
  obtain ⟨P⟩ := existence h hd he
  obtain ⟨Q,hn,hQ,hq⟩ := upper_actual P hd he he1 allCuts both
  refine ⟨⟨Q,hn,hQ,le_antisymm hq (lower_actual P hd he he1 _ _ Q hn hQ)⟩,?_⟩
  rintro _ ⟨Q,hn,hQ,rfl⟩
  exact lower_actual P hd he he1 _ _ Q hn hQ

theorem sharp_family (h : ℕ) (hd : 0 < d) (he : 0 < e) (he1 : e < 1) (both : Bool) :
    IsLeast (degrees h d e false both) 12 ∧ IsLeast (degrees h d e true both) 14 :=
  ⟨minimum_degree h hd he he1 false both, minimum_degree h hd he he1 true both⟩

#print axioms sharp_family
end Arnold1987.AllDims
