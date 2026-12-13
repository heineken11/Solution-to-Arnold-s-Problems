import HyperbolicMean
import HyperbolicRoots
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The exponential model with mean-zero, π-periodic primitives.
The divided difference of W at zero removes the poles of the cotangent. -/
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
namespace ExpModel

def center (f : ℝ → ℝ) (s : ℝ) := f s - avg f
def prim (f : ℝ → ℝ) (s : ℝ) := ∫ x in (0:ℝ)..s, f x

lemma avg_center {f : ℝ → ℝ} (hf : Continuous f) : avg (center f) = 0 := by
  unfold avg center avg
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul]
  have hp := pi_ne_zero
  field_simp
  ring

lemma prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) : HasDerivAt (prim f) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma prim_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (prim f) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun s => (prim_deriv hf.continuous s).differentiableAt,?_⟩
  rw [show deriv (prim f) = f from funext (fun s => (prim_deriv hf.continuous s).deriv)]
  exact hf

lemma prim_per {f : ℝ → ℝ} (hf : Continuous f) (hp : Periodic f π) (h0 : avg f = 0) :
    Periodic (prim f) π := by
  have hd (x : ℝ) : HasDerivAt (fun y => prim f (y+π) - prim f y) 0 x := by
    have hh := ((prim_deriv hf (x+π)).comp_add_const x π).fun_sub (prim_deriv hf x)
    rw [hp x,sub_self] at hh
    exact hh
  intro s
  have hv := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) s 0
  have hz : prim f π = 0 := (div_eq_zero_iff.mp h0).resolve_right pi_ne_zero
  rw [zero_add, show prim f 0 = 0 by simp [prim], hz, sub_zero] at hv
  exact sub_eq_zero.mp hv

def p (D c : ℝ) := center (prim (center (w D c)))
def u (D c s : ℝ) := s*mean D c + p D c s
def L₀ (D c s : ℝ) := D/2 * prim (dslope (W D c) 0) (sin s ^ 2)
def L (D c : ℝ) := center (L₀ D c)

variable {D : ℝ} (hd : 1 < D)
include hd

lemma p_smooth (c : ℝ) : ContDiff ℝ ∞ (p D c) :=
  (prim_smooth ((w_smooth hd c).sub contDiff_const)).sub contDiff_const

lemma p_per (c : ℝ) : Periodic (p D c) π := by
  have hw := (w_smooth hd c).continuous
  have h := prim_per (f := center (w D c)) (hw.sub continuous_const)
    (fun x => by simp only [center,w_per D c x]) (avg_center hw)
  intro x
  simp only [p,center,h x]

lemma p_avg (c : ℝ) : avg (p D c) = 0 :=
  avg_center (prim_smooth ((w_smooth hd c).sub contDiff_const)).continuous

lemma p_deriv (c s : ℝ) : HasDerivAt (p D c) (w D c s - mean D c) s :=
  (prim_deriv (f := center (w D c)) ((w_smooth hd c).continuous.sub continuous_const) s).sub_const _

lemma u_smooth (c : ℝ) : ContDiff ℝ ∞ (u D c) :=
  (contDiff_id.mul contDiff_const).add (p_smooth hd c)

lemma u_deriv (c s : ℝ) : HasDerivAt (u D c) (w D c s) s := by
  have h := ((hasDerivAt_id' s).mul_const (mean D c)).fun_add (p_deriv hd c s)
  rw [one_mul,add_sub_cancel] at h
  exact h

lemma slope_smooth (c : ℝ) : ContDiff ℝ ∞ (dslope (W D c) 0) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨_,h⟩ := W_analytic hd c 0
    exact h.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  have hh : ContDiffAt ℝ ∞ (fun t => (W D c t - W D c 0)/(t-0)) x :=
    ((W_smooth hd c).contDiffAt.sub contDiffAt_const).div
      (contDiffAt_id.sub contDiffAt_const) (by simpa using hx)
  apply hh.congr_of_eventuallyEq
  filter_upwards [dslope_eventuallyEq_slope_of_ne (W D c) hx] with t ht
  exact ht.trans (slope_def_field _ _ _)

lemma L₀_smooth (c : ℝ) : ContDiff ℝ ∞ (L₀ D c) :=
  contDiff_const.mul ((prim_smooth (slope_smooth hd c)).comp
    (show ContDiff ℝ ∞ (fun s : ℝ => sin s ^ 2) by fun_prop))

lemma L_smooth (c : ℝ) : ContDiff ℝ ∞ (L D c) :=
  (L₀_smooth hd c).sub contDiff_const

omit hd in
lemma L_per (D c : ℝ) : Periodic (L D c) π := by
  intro x
  simp only [L,center,L₀,sin_add_pi,neg_sq]

lemma L_avg (c : ℝ) : avg (L D c) = 0 := avg_center (L₀_smooth hd c).continuous

lemma L_deriv (c s : ℝ) : HasDerivAt (L D c)
    (D * dslope (W D c) 0 (sin s ^ 2) * sin s * cos s) s := by
  have h := (prim_deriv (slope_smooth hd c).continuous (sin s ^ 2)).comp s
    ((Real.hasDerivAt_sin s).fun_pow 2)
  convert (h.const_mul (D/2)).sub_const (avg (L₀ D c)) using 1
  norm_num
  ring

theorem phase_eq (c s : ℝ) :
    sin s * deriv (L D c) s = (D * deriv (u D c) s - 1) * cos s := by
  have h0 : W D c 0 = D⁻¹ := by simp [W]
  have ht := sub_smul_dslope (W D c) 0 (sin s ^ 2)
  rw [sub_zero,smul_eq_mul,h0] at ht
  rw [(L_deriv hd c s).deriv,(u_deriv hd c s).deriv,w]
  have hD : D ≠ 0 := by linarith
  linear_combination D * cos s * ht - cos s * mul_inv_cancel₀ hD

theorem cot_deriv (c s : ℝ) : deriv (L D c) s = (D*w D c s - 1)*Real.cot s := by
  by_cases hs : sin s = 0
  · simp [(L_deriv hd c s).deriv,Real.cot_eq_cos_div_sin,hs]
  have hh := phase_eq hd c s
  rw [(u_deriv hd c s).deriv] at hh
  rw [Real.cot_eq_cos_div_sin,← mul_div_assoc, eq_div_iff hs, mul_comm,hh]

theorem data {m : ℤ} (hm : 2 ≤ m) {c : ℝ} (hc : mean D c = 1/m) :
    Data D (m*(2*π)) (u D c) (L D c) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn : (m:ℝ) ≠ 0 := by linarith
  have hp : Periodic (p D c) (2*π) := by simpa only [two_nsmul, two_mul] using (p_per hd c).nsmul 2
  have hl : Periodic (L D c) (2*π) := by simpa only [two_nsmul, two_mul] using (L_per D c).nsmul 2
  refine ⟨u_smooth hd c,L_smooth hd c,?_,?_,?_,?_,phase_eq hd c⟩
  · intro s
    have hs := hp.zsmul m s
    rw [zsmul_eq_mul] at hs
    rw [u,u,hs,hc]
    field_simp
    ring
  · simpa only [zsmul_eq_mul] using hl.zsmul m
  · intro s
    rw [(u_deriv hd c s).deriv]
    exact (w_bound hd c s).1
  · intro s
    rw [(u_deriv hd c s).deriv]
    exact (w_bound hd c s).2

end ExpModel

open ExpModel in
theorem existence_exponential (D : ℝ) (hd : 1 < D) (m : ℤ) (hm : 2 ≤ m) :
    ∃! c, mean D c = 1/m ∧ Data D (m*(2*π)) (u D c) (L D c) ∧
      Periodic (p D c) π ∧ avg (p D c) = 0 ∧ Periodic (L D c) π ∧ avg (L D c) = 0 ∧
      (∀ s, u D c s = s/m + p D c s) ∧ (∀ s, deriv (p D c) s = w D c s - 1/m) ∧
      (∀ s, deriv (L D c) s = (D*w D c s-1)*Real.cot s) := by
  obtain ⟨c,hc,hu⟩ := choose_coeff hd (show (2:ℝ) ≤ m by exact_mod_cast hm)
  refine ⟨c,⟨hc,data hd hm hc,p_per hd c,p_avg hd c,L_per D c,L_avg hd c,?_,?_,cot_deriv hd c⟩,
    fun _ h => hu _ h.1⟩
  · intro s
    rw [u,hc,mul_one_div]
  · intro s
    rw [(p_deriv hd c s).deriv,hc]

open ExpModel in
theorem exponential_realization (D : ℝ) (hd : 1 < D) (m : ℤ) (hm : 2 ≤ m) :
    ∃! c, mean D c = 1/m ∧
      let F := rebuild D (u D c) (L D c)
      Hyper D F ∧ turn D F = m*(2*π) ∧ crossIndex D F = 1 - m/2 ∧
      ∀ s, (roots F s).ncard = (2*m).toNat := by
  obtain ⟨c,hc,hu⟩ := choose_coeff hd (show (2:ℝ) ≤ m by exact_mod_cast hm)
  have h := data hd hm hc
  have hf := h.rebuild_hyper hd ⟨m,rfl⟩
  have ht := (h.phase hd).turn_eq hf
  refine ⟨c,⟨hc,hf,ht,?_,count_roots_positive hf (by linarith) ht⟩,fun _ h => hu _ h.1⟩
  rw [crossIndex,ht]
  field_simp
  ring

#print axioms exponential_realization
#print axioms ExpModel.phase_eq
#print axioms existence_exponential
end ArnoldHyper
