import HyperbolicClass
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {F G : ℝ → ℝ}

instance : T2Space (Space D) := by
  apply Topology.IsEmbedding.t2Space (f:=jet)
  refine ⟨⟨rfl⟩, ?_⟩
  intro f g h
  exact Space.ext (funext fun x => congrArg (fun y : ℕ → C(ℝ,ℝ) => y 0 x) h)

theorem circle_of_periodic {X : Type} [TopologicalSpace X] [T2Space X]
    (g : ℝ → X) (hc : Continuous g) (hp : Function.Periodic g (2*Real.pi))
    (hi : ∀ a b, g a = g b → ∃ k : ℤ, a = b + k*(2*Real.pi)) :
    Nonempty (Circle ≃ₜ Set.range g) := by
  let G : ℝ → Set.range g := fun t => ⟨g t, t, rfl⟩
  have hG : Periodic G (2*π) := fun x => Subtype.ext (hp x)
  let Y : AddCircle (2*π) → Set.range g := hG.lift
  have hY : Continuous Y :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2*π))).continuous_iff.mpr
      (show Continuous G from hc.subtype_mk _)
  have hy : Bijective Y := by
    constructor
    · intro a b
      obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective b
      intro h
      obtain ⟨k,hk⟩ := hi u v (congrArg Subtype.val h)
      change (u : AddCircle (2*π)) = (v : AddCircle (2*π))
      symm
      refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k,?_⟩)
      rw [zsmul_eq_mul]
      linarith
    · rintro ⟨_,u,rfl⟩
      exact ⟨(u : AddCircle (2*π)),rfl⟩
  let e := Equiv.ofBijective Y hy
  haveI : CompactSpace (AddCircle (2*π)) := AddCircle.homeomorphCircle'.symm.compactSpace
  exact ⟨AddCircle.homeomorphCircle'.symm.trans (Continuous.homeoOfEquivCompactToT2 (f:=e) hY)⟩

#print axioms circle_of_periodic
end ArnoldHyper



