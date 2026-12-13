import FlowBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Positivity

/-! # Analyticity and completeness of the explicit field on ℝ × ℂ -/
noncomputable section
namespace Arnold1996
open scoped Real ContDiff

def field (p : ℝ × ℂ) : ℝ × ℂ := (0, lam p.1 * p.2)

theorem reflect_analytic (q : ℤ) (p : ℝ × ℂ) : AnalyticAt ℝ (reflectX q) p := by
  exact (analyticAt_const.sub analyticAt_fst).prod analyticAt_snd

theorem reflect_continuous (q : ℤ) : Continuous (reflectX q) :=
  continuous_iff_continuousAt.mpr fun p => (reflect_analytic q p).continuousAt

theorem reflect_smooth (q : ℤ) : ContDiff ℝ ∞ (reflectX q) :=
  contDiff_iff_contDiffAt.mpr fun p => (reflect_analytic q p).contDiffAt

theorem lam_analytic (x : ℝ) : AnalyticAt ℝ lam x := by
  have hc : AnalyticAt ℝ (fun x : ℝ => Real.cos (π*x)) x := by fun_prop
  have hi : AnalyticAt ℝ (fun x : ℝ => 2*π*x) x := by fun_prop
  exact ((Complex.ofRealCLM.analyticAt _).comp hc).neg.add
    (((Complex.ofRealCLM.analyticAt _).comp hi).fun_mul analyticAt_const)

theorem field_analytic (p : ℝ × ℂ) : AnalyticAt ℝ field p :=
  analyticAt_const.prod (((lam_analytic p.1).comp analyticAt_fst).fun_mul analyticAt_snd)

theorem field_smooth : ContDiff ℝ ∞ field :=
  contDiff_iff_contDiffAt.mpr fun p => (field_analytic p).contDiffAt

theorem flow_analytic (p : ℝ × ℝ × ℂ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ × ℂ => phi q.1 q.2) p := by
  have hx : AnalyticAt ℝ (fun q : ℝ × ℝ × ℂ => q.2.1) p :=
    analyticAt_fst.comp (f := fun q : ℝ × ℝ × ℂ => q.2) analyticAt_snd
  have hz : AnalyticAt ℝ (fun q : ℝ × ℝ × ℂ => q.2.2) p :=
    analyticAt_snd.comp (f := fun q : ℝ × ℝ × ℂ => q.2) analyticAt_snd
  have ht : AnalyticAt ℝ (fun q : ℝ × ℝ × ℂ => (q.1 : ℂ)) p :=
    (Complex.ofRealCLM.analyticAt _).comp analyticAt_fst
  have he : AnalyticAt ℝ Complex.exp (p.1 * lam p.2.1) :=
    analyticAt_cexp.restrictScalars
  have hl := (lam_analytic p.2.1).comp (f := fun q : ℝ × ℝ × ℂ => q.2.1) hx
  have hex := he.comp (f := fun q : ℝ × ℝ × ℂ => q.1 * lam q.2.1) (ht.fun_mul hl)
  exact hx.prod (hex.fun_mul hz)

/-- Every orbit solves the field equation for all real times. -/
theorem solves_field (p : ℝ × ℂ) (t : ℝ) :
    HasDerivAt (fun s => phi s p) (field (phi t p)) t := by
  have dz := ((((hasDerivAt_id' (t : ℂ)).mul_const (lam p.1)).cexp).mul_const p.2).comp_ofReal
  have dz' : HasDerivAt (fun s : ℝ => Complex.exp (s * lam p.1) * p.2)
      (lam p.1 * (Complex.exp (t * lam p.1) * p.2)) t := by
    convert dz using 1
    ring
  exact (hasDerivAt_const t p.1).prodMk dz'

/-- The two-sided flow has the group law and solves the autonomous equation. -/
theorem analytic_complete :
    (∀ p, AnalyticAt ℝ field p) ∧ ContDiff ℝ ∞ field ∧
    (∀ p, phi 0 p = p) ∧
    (∀ s t p, phi (s+t) p = phi s (phi t p)) ∧
    (∀ p t, HasDerivAt (fun s => phi s p) (field (phi t p)) t) :=
  ⟨field_analytic, field_smooth, phi_zero, phi_add, solves_field⟩

def HasReverser (t : ℝ) : Prop :=
  ∃ R : ℝ × ℂ → ℝ × ℂ, (∀ p, AnalyticAt ℝ R p) ∧ ContDiff ℝ ∞ R ∧
    Function.Involutive R ∧ ∀ p, R (phi t p) = phi (-t) (R p)

theorem reversible_odd_times {q : ℤ} {t : ℝ} (hq : Odd q)
    (ht : ∃ k : ℤ, (q : ℝ)*t = k) : HasReverser t :=
  ⟨reflectX q, reflect_analytic q, reflect_smooth q, reflect_inv q, reflect_reverse hq ht⟩

theorem reversible_one : HasReverser 1 := by
  exact reversible_odd_times (q := 1) (by exact ⟨0, by norm_num⟩) ⟨1, by norm_num⟩

theorem reversible_small (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ HasReverser t := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let q : ℤ := 2*n+1
  have hq : Odd q := ⟨n, rfl⟩
  have hp : 0 < (q : ℝ) := by unfold q; push_cast; positivity
  refine ⟨1 / (q : ℝ), by positivity, ?_, reversible_odd_times hq ⟨1, ?_⟩⟩
  · apply lt_of_le_of_lt _ hn
    apply one_div_le_one_div_of_le (by positivity)
    unfold q
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  · rw [mul_one_div, div_self hp.ne', Int.cast_one]

#print axioms analytic_complete
#print axioms reversible_one
#print axioms reversible_small
end Arnold1996
