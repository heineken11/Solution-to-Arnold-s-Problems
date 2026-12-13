import FlowDifferential
import Times
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Problem 1996–21 in Euclidean coordinates

Transport the complete flow by a real continuous linear equivalence. The
conclusions concern the usual Euclidean norm and smooth structure on ℝ³.
-/
noncomputable section
namespace Arnold1996.Euclidean
open scoped ContDiff

abbrev R3 := EuclideanSpace ℝ (Fin 3)

def coord : R3 ≃L[ℝ] (ℝ × ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [R3,Module.finrank_prod,Complex.finrank_real_complex])

def V (p : R3) := coord.symm (field (coord p))
def flow (t : ℝ) (p : R3) := coord.symm (phi t (coord p))

theorem V_analytic (p : R3) : AnalyticAt ℝ V p :=
  (coord.symm.toContinuousLinearMap.analyticAt _).comp
    ((field_analytic _).comp (coord.toContinuousLinearMap.analyticAt p))

theorem flow_analytic3 (p : ℝ × R3) : AnalyticAt ℝ (fun q : ℝ × R3 => flow q.1 q.2) p := by
  have ha : AnalyticAt ℝ (fun q : ℝ × R3 => (q.1,coord q.2)) p :=
    analyticAt_fst.prod ((coord.toContinuousLinearMap.analyticAt p.2).comp analyticAt_snd)
  exact (coord.symm.toContinuousLinearMap.analyticAt _).comp
    ((flow_analytic _).comp ha)

theorem flow_solves (p : R3) (t : ℝ) :
    HasDerivAt (fun s => flow s p) (V (flow t p)) t := by
  unfold V flow
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact coord.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (solves_field _ _)

def AnalyticReverse (t : ℝ) : Prop :=
  ∃ R : R3 → R3, (∀ p, AnalyticAt ℝ R p) ∧ ContDiff ℝ ∞ R ∧
    Function.Involutive R ∧ ∀ p, R (flow t p) = flow (-t) (R p)

theorem transport_reverse {t : ℝ} (h : HasReverser t) : AnalyticReverse t := by
  obtain ⟨R,hR,_,hi,he⟩ := h
  let S := fun p : R3 => coord.symm (R (coord p))
  have hs (p) : AnalyticAt ℝ S p :=
    (coord.symm.toContinuousLinearMap.analyticAt _).comp
      ((hR _).comp (coord.toContinuousLinearMap.analyticAt p))
  refine ⟨S,hs,contDiff_iff_contDiffAt.mpr (fun p => (hs p).contDiffAt),?_,?_⟩
  · intro p; simp [S,hi (coord p)]
  · intro p; simp [S,flow,he]

theorem reverse_iff {t : ℝ} :
    (∃ H : R3 ≃ₜ R3, ∀ p, H (flow t p) = flow (-t) (H p)) ↔ AnalyticReverse t := by
  constructor
  · rintro ⟨H,h⟩
    apply transport_reverse
    apply (reversible_classification t).1.mp
    refine ⟨coord.symm.toHomeomorph.trans (H.trans coord.toHomeomorph),?_⟩
    intro p
    have hh := congrArg coord (h (coord.symm p))
    change coord (H (coord.symm (phi t p))) = phi (-t) (coord (H (coord.symm p)))
    simpa [flow] using hh
  · rintro ⟨R,_,hs,hi,hr⟩
    exact ⟨{ toEquiv := hi.toPerm R, continuous_toFun := hs.continuous,
             continuous_invFun := hs.continuous },hr⟩

theorem sampled_reversible (t : ℝ) :
    (∃ H : R3 ≃ₜ R3, ∀ p, H (flow t p) = flow (-t) (H p)) ↔
      ∃ r : ℚ, (r : ℝ) = t ∧ Odd r.den := by
  rw [← (reversible_classification t).2]
  constructor
  · rintro ⟨H,h⟩
    refine ⟨coord.symm.toHomeomorph.trans (H.trans coord.toHomeomorph),?_⟩
    intro p
    have hh := congrArg coord (h (coord.symm p))
    change coord (H (coord.symm (phi t p))) = phi (-t) (coord (H (coord.symm p)))
    simpa [flow] using hh
  · exact fun h => reverse_iff.mpr (transport_reverse ((reversible_classification t).1.mp h))

theorem no_reverse (H : R3 ≃ₜ R3) :
    ¬ ∀ t p, H (flow t p) = flow (-t) (H p) := by
  intro h
  apply no_homeomorphic_reverser (coord.symm.toHomeomorph.trans (H.trans coord.toHomeomorph))
  intro t p
  have hh := congrArg coord (h t (coord.symm p))
  change coord (H (coord.symm (phi t p))) = phi (-t) (coord (H (coord.symm p)))
  simpa [flow] using hh

theorem no_field_reverse (H : R3 → R3) (hc : ContDiff ℝ 1 H) (hi : Function.Involutive H) :
    ¬ ∀ p, fderiv ℝ H p (V p) = - V (H p) := by
  intro h
  let K := coord ∘ H ∘ coord.symm
  have hk : ContDiff ℝ 1 K := coord.contDiff.comp (hc.comp coord.symm.contDiff)
  have hi' : Function.Involutive K := by
    intro p; simp [K,hi (coord.symm p)]
  apply no_field_reversing_involution K hk hi'
  intro p
  have hh := ((hc.differentiable le_rfl) (coord.symm p)).hasFDerivAt
  have hd := (coord.toContinuousLinearMap.hasFDerivAt.comp p
    (hh.comp p coord.symm.toContinuousLinearMap.hasFDerivAt)).fderiv
  have he := h (coord.symm p)
  unfold V at he
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  change (fderiv ℝ (coord.toContinuousLinearMap ∘ H ∘ coord.symm) p)
    (field p) = _
  rw [hd]
  change coord (fderiv ℝ H (coord.symm p) (coord.symm (field p))) = _
  rw [he,map_neg,ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem arnold_1996_21_euclidean :
    (∀ p, AnalyticAt ℝ V p) ∧ ContDiff ℝ ∞ V ∧
    (∀ p, AnalyticAt ℝ (fun q : ℝ × R3 => flow q.1 q.2) p) ∧
    (∀ p, flow 0 p = p) ∧ (∀ s t p, flow (s+t) p = flow s (flow t p)) ∧
    (∀ p t, HasDerivAt (fun s => flow s p) (V (flow t p)) t) ∧
    AnalyticReverse 1 ∧ (∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ AnalyticReverse t) ∧
    (∀ H : R3 ≃ₜ R3, ¬ ∀ t p, H (flow t p) = flow (-t) (H p)) ∧
    (∀ H : R3 → R3, ContDiff ℝ 1 H → Function.Involutive H →
      ¬ ∀ p, fderiv ℝ H p (V p) = - V (H p)) := by
  refine ⟨V_analytic,contDiff_iff_contDiffAt.mpr (fun p => (V_analytic p).contDiffAt),
    flow_analytic3,?_,?_,flow_solves,transport_reverse reversible_one,?_,no_reverse,no_field_reverse⟩
  · intro p; simp [flow]
  · intro s t p; simp [flow,phi_add]
  · intro ε hε
    obtain ⟨t,ht,ht',h⟩ := reversible_small ε hε
    exact ⟨t,ht,ht',transport_reverse h⟩

#print axioms sampled_reversible
#print axioms arnold_1996_21_euclidean
end Arnold1996.Euclidean
