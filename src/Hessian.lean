import Hyperbolic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Mul

open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper

/-!
# Cartesian Hessians of homogeneous functions

Use the complex plane as a real normed vector space with basis (1, i).
All derivatives of functions of a complex variable below are over the reals.
The logarithmic polar map has coordinate velocities z and iz, simplifying the
two applications of the chain rule.
-/

def cartesian (D : ℝ) (F : ℝ → ℝ) (z : ℂ) : ℝ := ‖z‖^D * F z.arg

def angular (g : ℂ → ℝ) (x : ℝ) : ℝ := g (Complex.exp (↑x * Complex.I))

def hessianDet (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  let H := fderiv ℝ (fderiv ℝ g) z
  H 1 1 * H Complex.I Complex.I - H 1 Complex.I * H Complex.I 1

structure CartesianHyper (D : ℝ) (g : ℂ → ℝ) : Prop where
  origin : g 0 = 0
  homogeneous : ∀ a : ℝ, 0 < a → ∀ z : ℂ, g (a • z) = a^D * g z
  smooth : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ g z
  negative : ∀ z : ℂ, z ≠ 0 → hessianDet g z < 0

variable {D : ℝ} {F : ℝ → ℝ} {g : ℂ → ℝ}

theorem cartesian_exp (D : ℝ) (hp : Periodic F (2*π)) (w : ℂ) :
    cartesian D F (Complex.exp w) = Real.exp (D*w.re) * F w.im := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (Complex.exp_log (Complex.exp_ne_zero w))
  have hi := congrArg Complex.im hn
  simp [Complex.log_im] at hi
  rw [cartesian, Complex.norm_exp, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, mul_comm w.re D, hi, hp.int_mul n]

/-- The angular restriction of the homogeneous extension. -/
theorem angular_cartesian (D : ℝ) (hp : Periodic F (2*π)) :
    angular (cartesian D F) = F := by
  ext x
  simp [angular, cartesian_exp D hp]

theorem cartesian_homogeneous (D : ℝ) (F : ℝ → ℝ) (a : ℝ) (ha : 0 < a) (z : ℂ) :
    cartesian D F (a • z) = a^D * cartesian D F z := by
  rw [cartesian, cartesian, norm_smul, Real.norm_of_nonneg ha.le,
    Real.mul_rpow ha.le (norm_nonneg _), Complex.real_smul, Complex.arg_real_mul _ ha, mul_assoc]

/-- A smooth logarithm near a prescribed nonzero point, including points
on the branch cut of the principal argument. -/
private def logNear (z w : ℂ) := Complex.log (w / z) + Complex.log z

private theorem logNear_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (logNear z) z := by
  have hm : z/z ∈ Complex.slitPlane := by rw [div_self hz]; exact Complex.one_mem_slitPlane
  have hs : ContDiffAt ℝ ∞ Complex.log (z/z) :=
    (Complex.contDiffAt_log hm).restrict_scalars ℝ
  exact (hs.comp (f := fun w : ℂ => w / z) z (contDiffAt_id.div_const z)).add contDiffAt_const

private theorem exp_logNear {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    Complex.exp (logNear z w) = w := by
  rw [logNear, Complex.exp_add, Complex.exp_log (div_ne_zero hw hz),
    Complex.exp_log hz, div_mul_cancel₀ _ hz]

theorem cartesian_smooth (D : ℝ) (hf : ContDiff ℝ ∞ F) (hp : Periodic F (2*π))
    {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (cartesian D F) z := by
  have hr := Complex.reCLM.contDiff.contDiffAt.comp z (logNear_smooth hz)
  have hi := Complex.imCLM.contDiff.contDiffAt.comp z (logNear_smooth hz)
  have hs : ContDiffAt ℝ ∞
      (fun w : ℂ => Real.exp (D*(logNear z w).re) * F (logNear z w).im) z :=
    (contDiffAt_const.mul hr).exp.mul (hf.contDiffAt.comp z hi)
  apply hs.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact (congrArg (cartesian D F) (exp_logNear hz hw)).symm.trans (cartesian_exp D hp _)

/-- Joint smoothness survives extension from angle to the punctured plane. -/
theorem cartesian_family (D : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun w : ℝ × ℝ => f w.1 w.2))
    (hp : ∀ t, Periodic (f t) (2*π)) (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => cartesian D (f w.1) w.2) (t,z) := by
  have hl := (logNear_smooth hz).comp (t,z) contDiffAt_snd
  have hr := Complex.reCLM.contDiff.contDiffAt.comp (t,z) hl
  have hi := Complex.imCLM.contDiff.contDiffAt.comp (t,z) hl
  have hs : ContDiffAt ℝ ∞
      (fun w : ℝ × ℂ => Real.exp (D*(logNear z w.2).re) * f w.1 (logNear z w.2).im) (t,z) :=
    (contDiffAt_const.mul hr).exp.mul (hf.contDiffAt.comp (t,z) (contDiffAt_fst.prodMk hi))
  apply hs.congr_of_eventuallyEq
  have hne : ∀ᶠ w : ℝ × ℂ in 𝓝 (t,z), w.2 ≠ 0 :=
    (continuous_snd.tendsto (t,z)).eventually (eventually_ne_nhds hz)
  filter_upwards [hne] with w hw
  exact (congrArg (cartesian D (f w.1)) (exp_logNear hz hw)).symm.trans
    (cartesian_exp D (hp w.1) _)

/-- Logarithmic polar coordinates. The two coordinate velocities are orthogonal
and both have length exp(t). -/
def polar (t x : ℝ) : ℂ := Complex.exp (↑t + ↑x * Complex.I)

lemma polar_ne (t x : ℝ) : polar t x ≠ 0 := Complex.exp_ne_zero _

lemma polar_zero (x : ℝ) : polar 0 x = Complex.exp (↑x * Complex.I) := by simp [polar]

lemma polar_norm (t x : ℝ) : ‖polar t x‖ = Real.exp t := by simp [polar, Complex.norm_exp]

lemma cartesian_polar (D : ℝ) (hp : Periodic F (2*π)) (t x : ℝ) :
    cartesian D F (polar t x) = Real.exp (D*t) * F x := by simp [polar, cartesian_exp D hp]

private theorem polar_d₁ (t x : ℝ) :
    HasDerivAt (fun s => polar s x) (polar t x) t := by
  simpa [polar] using ((hasDerivAt_id' t).ofReal_comp.add_const (↑x * Complex.I)).cexp

private theorem polar_d₂ (t x : ℝ) :
    HasDerivAt (polar t) (polar t x * Complex.I) x := by
  simpa [polar] using (((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).const_add (t:ℂ)).cexp

private theorem first₁ (D : ℝ) (hf : ContDiff ℝ ∞ F) (hp : Periodic F (2*π)) (t x : ℝ) :
    fderiv ℝ (cartesian D F) (polar t x) (polar t x) = Real.exp (D*t)*D*F x := by
  have hh := ((cartesian_smooth D hf hp (polar_ne t x)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t (polar_d₁ t x)
  simp only [comp_def, cartesian_polar D hp] at hh
  simpa using hh.unique (((hasDerivAt_id' t).const_mul D).exp.mul_const (F x))

private theorem first₂ (D : ℝ) (hf : ContDiff ℝ ∞ F) (hp : Periodic F (2*π)) (t x : ℝ) :
    fderiv ℝ (cartesian D F) (polar t x) (polar t x * Complex.I) =
      Real.exp (D*t)*deriv F x := by
  have hh := ((cartesian_smooth D hf hp (polar_ne t x)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt x (polar_d₂ t x)
  simp only [comp_def, cartesian_polar D hp] at hh
  exact hh.unique ((diff hf x).const_mul (Real.exp (D*t)))

/-- The actual second Fréchet derivative, evaluated on the moving frame. -/
theorem hessian_frame (D : ℝ) (hf : ContDiff ℝ ∞ F) (hp : Periodic F (2*π)) (t x : ℝ) :
    let z := polar t x
    let j := z * Complex.I
    let H := fderiv ℝ (fderiv ℝ (cartesian D F)) z
    H z z = Real.exp (D*t) * (D*(D-1)*F x) ∧
    H z j = Real.exp (D*t) * ((D-1)*deriv F x) ∧
    H j z = Real.exp (D*t) * ((D-1)*deriv F x) ∧
    H j j = Real.exp (D*t) * (deriv (deriv F) x + D*F x) := by
  have hh : ContDiffAt ℝ ∞ (fderiv ℝ (cartesian D F)) (polar t x) :=
    (cartesian_smooth D hf hp (polar_ne t x)).fderiv_right le_rfl
  have hd := (hh.differentiableAt (by simp)).hasFDerivAt
  have ht := hd.comp_hasDerivAt t (polar_d₁ t x)
  have hx := hd.comp_hasDerivAt x (polar_d₂ t x)
  have he := ((hasDerivAt_id' t).const_mul D).exp
  have h₁ := ht.clm_apply (polar_d₁ t x)
  have h₂ := ht.clm_apply ((polar_d₁ t x).mul_const Complex.I)
  have h₃ := hx.clm_apply (polar_d₂ t x)
  have h₄ := hx.clm_apply ((polar_d₂ t x).mul_const Complex.I)
  simp only [comp_def, first₁ D hf hp] at h₁ h₃
  simp only [comp_def, first₂ D hf hp] at h₂ h₄
  have h₁' := h₁.unique ((he.mul_const D).mul_const (F x))
  have h₂' := h₂.unique (he.mul_const (deriv F x))
  have h₃' := h₃.unique ((diff hf x).const_mul (Real.exp (D*t)*D))
  have h₄' := h₄.unique
    ((diff (contDiff_infty_iff_deriv.mp hf).2 x).const_mul (Real.exp (D*t)))
  rw [first₂ D hf hp] at h₃'
  rw [mul_assoc, Complex.I_mul_I, mul_neg_one, map_neg, first₁ D hf hp] at h₄'
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h₁'
  · linear_combination h₂'
  · linear_combination h₃'
  · linear_combination h₄'

private theorem bilinear_expand (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (u v : ℂ) (a b c d : ℝ) :
    H (a • u + b • v) (c • u + d • v) =
      a * (c * H u u + d * H u v) + b * (c * H v u + d * H v v) := by
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem det_basis (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (u v : ℂ) (a b : ℝ) :
    let z := a • u + b • v
    let j := (-b) • u + a • v
    H z z * H j j - H z j * H j z =
      (a^2+b^2)^2 * (H u u * H v v - H u v * H v u) := by
  simp only [bilinear_expand]
  ring

private theorem det_frame (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) :
    H z z * H (z * Complex.I) (z * Complex.I) -
      H z (z * Complex.I) * H (z * Complex.I) z =
    (‖z‖^2)^2 * (H 1 1 * H Complex.I Complex.I - H 1 Complex.I * H Complex.I 1) := by
  have ha : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul]
  have hb : (-z.im) • (1 : ℂ) + z.re • Complex.I = z * Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hc : z.re^2 + z.im^2 = ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simpa only [ha,hb,hc] using det_basis H 1 Complex.I z.re z.im

/-- This identity relates the Cartesian Hessian determinant in the standard frame
to the angular expression, including the radial factor. -/
theorem hessian_polar (D : ℝ) (hf : ContDiff ℝ ∞ F) (hp : Periodic F (2*π)) (t x : ℝ) :
    (Real.exp t ^ 2)^2 * hessianDet (cartesian D F) (polar t x) =
    Real.exp (D*t)^2 * det D F x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hessian_frame D hf hp t x
  have hb := det_frame (fderiv ℝ (fderiv ℝ (cartesian D F)) (polar t x)) (polar t x)
  rw [h₁,h₂,h₃,h₄,polar_norm] at hb
  unfold hessianDet det
  rw [← hb]
  ring

theorem hessian_neg_iff (D : ℝ) (hf : ContDiff ℝ ∞ F) (hp : Periodic F (2*π)) :
    (∀ z : ℂ, z ≠ 0 → hessianDet (cartesian D F) z < 0) ↔ ∀ x, det D F x < 0 := by
  constructor
  · intro hn x
    have h := hessian_polar D hf hp 0 x
    simp only [mul_zero, Real.exp_zero, one_pow, one_mul] at h
    rw [← h]
    exact hn _ (polar_ne 0 x)
  · intro hn z hz
    obtain ⟨t, x, rfl⟩ : ∃ t x : ℝ, z = polar t x := by
      exact ⟨(Complex.log z).re, (Complex.log z).im, by
        rw [polar, Complex.re_add_im, Complex.exp_log hz]⟩
    have h : (Real.exp t^2)^2 * hessianDet (cartesian D F) (polar t x) < 0 := by
      rw [hessian_polar D hf hp]
      exact mul_neg_of_pos_of_neg (by positivity) (hn x)
    exact neg_of_mul_neg_right h (by positivity)

private lemma angle_vector (x θ : ℝ) :
    Complex.exp (↑θ * Complex.I) = Real.cos (θ-x) • polar 0 x +
      Real.sin (θ-x) • (polar 0 x * Complex.I) := by
  have hs : Complex.exp (↑θ * Complex.I) = Complex.exp (↑(θ-x) * Complex.I) * polar 0 x := by
    rw [polar_zero, ← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_sub]
    ring
  rw [hs, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.real_smul, Complex.real_smul]
  ring

/-- Directional value of the Cartesian Hessian on the unit circle, with
the test angle measured in the fixed Cartesian frame. -/
theorem directional_Hessian {D : ℝ} {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F)
    (hp : Periodic F (2*π)) (x θ : ℝ) :
    fderiv ℝ (fderiv ℝ (cartesian D F)) (Complex.exp (↑x * Complex.I))
      (Complex.exp (↑θ * Complex.I)) (Complex.exp (↑θ * Complex.I)) =
      D*(D-1)*F x * Real.cos (θ-x)^2 + 2*((D-1)*deriv F x)*Real.cos (θ-x)*Real.sin (θ-x)
      + (deriv (deriv F) x + D*F x)*Real.sin (θ-x)^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hessian_frame D hf hp 0 x
  rw [← polar_zero x, angle_vector x θ, bilinear_expand, h₁, h₂, h₃, h₄,
    mul_zero, Real.exp_zero]
  ring

theorem angular_periodic (g : ℂ → ℝ) : Periodic (angular g) (2*π) := by
  intro x
  apply congrArg g
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨1, ?_⟩
  push_cast
  ring

theorem angular_smooth (hs : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ g z) :
    ContDiff ℝ ∞ (angular g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hc : ContDiff ℝ ∞ (fun x : ℝ => Complex.exp (↑x * Complex.I)) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  exact (hs _ (Complex.exp_ne_zero _)).comp x hc.contDiffAt

theorem cartesian_angular {D : ℝ} (hD : 1 < D) (hz : g 0 = 0)
    (hh : ∀ a : ℝ, 0 < a → ∀ z : ℂ, g (a • z) = a^D * g z) :
    cartesian D (angular g) = g := by
  ext z
  by_cases hn : z = 0
  · subst z
    simp [cartesian,hz,Real.zero_rpow (show D ≠ 0 by linarith)]
  unfold cartesian angular
  rw [← hh ‖z‖ (norm_pos_iff.mpr hn), Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

theorem Hyper.to_cartesian (hf : Hyper D F) (hD : 1 < D) : CartesianHyper D (cartesian D F) where
  origin := by simp [cartesian,Real.zero_rpow (show D ≠ 0 by linarith)]
  homogeneous := cartesian_homogeneous D F
  smooth _ hz := cartesian_smooth D hf.sm hf.per hz
  negative := (hessian_neg_iff D hf.sm hf.per).mpr hf.neg

theorem CartesianHyper.to_angular (hg : CartesianHyper D g) (hD : 1 < D) : Hyper D (angular g) where
  sm := angular_smooth hg.smooth
  per := angular_periodic g
  neg := by
    apply (hessian_neg_iff D (angular_smooth hg.smooth) (angular_periodic g)).mp
    rw [cartesian_angular hD hg.origin hg.homogeneous]
    exact hg.negative

theorem cartesian_iff (hD : 1 < D) (hp : Periodic F (2*π)) :
    CartesianHyper D (cartesian D F) ↔ Hyper D F := by
  constructor
  · intro hg
    simpa only [angular_cartesian D hp] using hg.to_angular hD
  · exact fun h => h.to_cartesian hD

/-- Bijection between the angular model and the real homogeneous hyperbolic functions. -/
def cartesianEquiv (hD : 1 < D) :
    {F : ℝ → ℝ // Hyper D F} ≃ {g : ℂ → ℝ // CartesianHyper D g} where
  toFun f := ⟨cartesian D f.val, f.property.to_cartesian hD⟩
  invFun g := ⟨angular g.val, g.property.to_angular hD⟩
  left_inv f := Subtype.ext (angular_cartesian D f.property.per)
  right_inv g := Subtype.ext (cartesian_angular hD g.property.origin g.property.homogeneous)

#print axioms cartesian_smooth
#print axioms cartesian_family
#print axioms hessian_frame
#print axioms directional_Hessian
#print axioms hessian_polar
#print axioms hessian_neg_iff
#print axioms cartesianEquiv

end ArnoldHyper
