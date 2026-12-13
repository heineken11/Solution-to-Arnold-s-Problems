import Flow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Independent infinitesimal obstruction for Arnold 1996–21

At the origin every transverse vector has eigenvalue -1. A reversing
involution would carry one such vector to a nonzero vector with eigenvalue
+1 at the image equilibrium. This proof works for a C¹ involution.
-/

noncomputable section
namespace Arnold1996
open Filter
open scoped Real Topology ContDiff

def ReversesField (H : ℝ × ℂ → ℝ × ℂ) : Prop :=
  ∀ p, (fderiv ℝ H p) (field p) = -field (H p)

theorem lam_not_real_nonneg (x r : ℝ) (hr : 0 ≤ r) : lam x ≠ (r : ℂ) := by
  intro h
  have hi := congrArg Complex.im h
  rw [lam_im, Complex.ofReal_im] at hi
  have hx := (mul_eq_zero.mp hi).resolve_left (show 2*π ≠ 0 by positivity)
  have he := congrArg Complex.re h
  rw [lam_re, Complex.ofReal_re, hx, mul_zero, Real.cos_zero] at he
  linarith

theorem field_zero_iff (p : ℝ × ℂ) : field p = 0 ↔ p.2 = 0 := by
  have hl : lam p.1 ≠ 0 := by simpa using lam_not_real_nonneg p.1 0 le_rfl
  simp [field, Prod.mk_eq_zero, hl]

/-- Differentiating the reversing equation at time zero. -/
theorem reverses_field_of_flow {H : ℝ × ℂ → ℝ × ℂ} (hd : Differentiable ℝ H)
    (hr : ReversesFlow H) : ReversesField H := by
  intro p
  have hl := (hd _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (solves_field p 0)
  rw [phi_zero] at hl
  have ht := (solves_field (H p) (-(0 : ℝ))).scomp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
  have hfn : H ∘ (fun t => phi t p) = (fun t => phi t (H p)) ∘ (-(fun t : ℝ => t)) :=
    funext fun t => hr t p
  rw [hfn] at hl
  simpa using hl.unique ht

private theorem scale_derivative {v : ℝ → ℝ × ℂ} (hv : Continuous v) :
    HasDerivAt (fun t => t • v t) (v 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (show Tendsto v (𝓝[≠] (0 : ℝ)) (𝓝 (v 0)) from hv.continuousWithinAt).congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  simp only [zero_add, zero_smul, sub_zero, inv_smul_smul₀ (show t ≠ 0 from ht)]

/-- Along any curve through an equilibrium, the linearized field has
transverse multiplier λ and first component zero. -/
theorem field_on_curve {g : ℝ → ℝ × ℂ} {v : ℝ × ℂ}
    (hg : HasDerivAt g v 0) (hz : (g 0).2 = 0) :
    HasDerivAt (field ∘ g) (0, lam (g 0).1 * v.2) 0 := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hg
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hg
  have hc := (lam_analytic (g 0).1).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun t => (g t).1) 0 hx
  have hy' : HasDerivAt (fun t => (g t).2) v.2 0 := hy
  have hp := hc.fun_mul hy'
  simp only [hz, mul_zero, zero_add] at hp
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hp

theorem no_field_reversing_involution (H : ℝ × ℂ → ℝ × ℂ) (hc : ContDiff ℝ 1 H)
    (hi : Function.Involutive H) : ¬ ReversesField H := by
  intro hr
  let w : ℝ × ℂ := (0,1)
  let c : ℝ → ℝ × ℂ := fun t => (0,(t : ℂ))
  let v : ℝ → ℝ × ℂ := fun t => fderiv ℝ H (c t) w
  have hd := hc.differentiable le_rfl
  have hc' : HasDerivAt c w 0 := by
    have hu : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hu
  have hv : Continuous v :=
    ((hc.continuous_fderiv le_rfl).comp (show Continuous c by unfold c; fun_prop)).clm_apply
      continuous_const
  have hfield (t : ℝ) : field (c t) = -(t • w) := by
    simp [c, field, lam, w, Complex.real_smul, -Complex.ofReal_cos]
  have hid : (field ∘ (H ∘ c)) = fun t => t • v t := by
    funext t
    have h := hr (c t)
    rw [hfield, map_neg, map_smul, neg_inj] at h
    exact h.symm
  have hzero : ((H ∘ c) 0).2 = 0 :=
    (field_zero_iff _).mp (by
      change (field ∘ (H ∘ c)) 0 = 0
      rw [hid]
      exact zero_smul _ _)
  have hcurve : HasDerivAt (H ∘ c) (v 0) 0 :=
    (hd _).hasFDerivAt.comp_hasDerivAt 0 hc'
  have he := field_on_curve hcurve hzero
  rw [hid] at he
  have hv0 := (scale_derivative hv).unique he
  have hvZero : v 0 = 0 := by
    have hl : lam ((H ∘ c) 0).1 ≠ 1 := by
      simpa using lam_not_real_nonneg ((H ∘ c) 0).1 1 zero_le_one
    have hv2 : lam ((H ∘ c) 0).1 * (v 0).2 = (v 0).2 := congrArg Prod.snd hv0.symm
    have hfirst := congrArg Prod.fst hv0
    exact Prod.ext hfirst ((mul_left_eq_self₀.mp hv2).resolve_left hl)
  have hi' : H ∘ (H ∘ c) = c := funext fun t => hi (c t)
  have hret := (hd _).hasFDerivAt.comp_hasDerivAt 0 hcurve
  rw [hi', hvZero, map_zero] at hret
  have hw : w = 0 := hc'.unique hret
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg Prod.snd hw)

#print axioms no_field_reversing_involution
#print axioms reverses_field_of_flow
end Arnold1996
