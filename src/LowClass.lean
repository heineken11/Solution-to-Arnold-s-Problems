import LowSort
import LowProductJoin
import LowDegreeContract

/-! # Classification of connected components for all degrees less than one -/
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ}

theorem negative_same_turn (hd : D < 0) (f g : Space D) (hn : turn D f.fn ≠ 0)
    (he : turn D f.fn = turn D g.fn) : g ∈ connectedComponent f := by
  obtain ⟨m,hm,hf⟩ := negative_turn_form hd f hn
  obtain ⟨F,u,hff,hf0,hu,hwu,hfu⟩ := sorted_transfer hd f hm hf
  obtain ⟨G,v,hgg,hg0,hv,hwv,hgv⟩ := sorted_transfer hd g hm (he.symm.trans hf)
  obtain ⟨hpu,hpu0,hru⟩ := sorted_product hd hm u hu hwu
  obtain ⟨hpv,hpv0,hrv⟩ := sorted_product hd hm v hv hwv
  let a : Space D := ⟨profile u,hpu⟩
  let b : Space D := ⟨profile v,hpv⟩
  have hfa : a ∈ connectedComponent F :=
    mem_of_smooth (join_fixed_roots hd.ne F.hyp hpu
      (roots_global F.hyp hpu (hfu.trans hru.symm)) hf0 hpu0)
  have hgb : b ∈ connectedComponent G :=
    mem_of_smooth (join_fixed_roots hd.ne G.hyp hpv
      (roots_global G.hyp hpv (hgv.trans hrv.symm)) hg0 hpv0)
  have hab : b ∈ connectedComponent a := mem_of_smooth (profile_join hd hm u v hu hv hwu hwv)
  rw [connectedComponent_eq hff,connectedComponent_eq hfa,connectedComponent_eq hab,
    ← connectedComponent_eq hgb, ← connectedComponent_eq hgg]
  exact mem_connectedComponent

theorem low_classification (hd : D ≠ 0) (hD : D < 1) (f g : Space D) :
    g ∈ connectedComponent f ↔ turn D f.fn = turn D g.fn ∧
      (turn D f.fn = 0 →
        ((∀ x, 0 < f.fn x) ∧ (∀ x, 0 < g.fn x)) ∨
        ((∀ x, f.fn x < 0) ∧ (∀ x, g.fn x < 0))) := by
  constructor
  · intro h
    exact ⟨turn_equal f g h, fun hz =>
      (zero_free_component hd hD f g ((low_zero_iff hd hD f.hyp).mp hz)).mp h⟩
  · rintro ⟨he,hz⟩
    by_cases hn : turn D f.fn = 0
    · exact (zero_free_component hd hD f g ((low_zero_iff hd hD f.hyp).mp hn)).mpr (hz hn)
    · rcases hd.lt_or_gt with h|h
      · exact negative_same_turn h f g hn he
      · exact (hn (zero_free_turn hd hD f.hyp (f.hyp.no_root h hD))).elim

#print axioms low_classification
end ArnoldHyper
