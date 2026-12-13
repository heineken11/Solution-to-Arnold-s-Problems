import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper

/-! The angular model of homogeneous functions and the phase transformation.
A path constructed below has joint smoothness in the path variable and angle. -/

def det (D : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  D*(D-1)*F x*(deriv (deriv F) x + D*F x) - ((D-1)*deriv F x)^2

structure Hyper (D : ℝ) (F : ℝ → ℝ) : Prop where
  sm : ContDiff ℝ ∞ F
  per : Periodic F (2*π)
  neg : ∀ x, det D F x < 0

def Z (D : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℂ :=
  ↑(deriv F x) + ↑(D*F x)*Complex.I

variable {D : ℝ} {F G : ℝ → ℝ}

theorem Hyper.simple (h : Hyper D F) {x : ℝ} (hx : F x = 0) : deriv F x ≠ 0 := by
  intro hv
  simpa [det,hx,hv] using h.neg x

theorem Hyper.nz (h : Hyper D F) (x : ℝ) : Z D F x ≠ 0 := by
  intro hx
  have h1 := congrArg Complex.re hx
  have h2 := congrArg Complex.im hx
  simp [Z] at h1 h2
  rcases h2 with h2 | h2
  · simpa [det, h1, h2] using h.neg x
  · exact h.simple h2 h1

theorem Hyper.smoothZ (h : Hyper D F) : ContDiff ℝ ∞ (Z D F) := by
  have h1 := (contDiff_infty_iff_deriv.mp h.sm).2
  exact (Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h.sm)).mul contDiff_const)

theorem per_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (h : Periodic f t) : Periodic (deriv f) t := by
  intro x
  rw [← deriv_comp_add_const, h.funext]

theorem Hyper.perZ (h : Hyper D F) : Periodic (Z D F) (2*π) := by
  intro x
  simp only [Z,h.per x,per_deriv h.per x]

def lift (z : ℝ → ℂ) (x : ℝ) := Complex.log (z 0) + ∫ s in (0:ℝ)..x, deriv z s / z s

theorem lift_spec {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hn : ∀ x, z x ≠ 0) :
    ContDiff ℝ ∞ (lift z) ∧ (∀ x, Complex.exp (lift z x) = z x) ∧
    ∀ x, HasDerivAt (lift z) (deriv z x / z x) x := by
  have hd := (contDiff_infty_iff_deriv.mp hz).1
  have hq : ContDiff ℝ ∞ (fun x => deriv z x / z x) :=
    by simpa only [div_eq_mul_inv] using (contDiff_infty_iff_deriv.mp hz).2.mul (hz.inv hn)
  have h := hq.continuous
  have hl : ∀ x, HasDerivAt (lift z) (deriv z x / z x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt).const_add _
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hl x).differentiableAt, ?_⟩, ?_, hl⟩
  · rw [show deriv (lift z) = _ from funext (fun x => (hl x).deriv)]
    exact hq
  · have hh (x : ℝ) : HasDerivAt (fun s => z s * Complex.exp (-(lift z s))) 0 x := by
      convert (hd x).hasDerivAt.mul (hl x).neg.cexp using 1
      have := hn x
      field_simp
      ring
    intro x
    have hc := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
      (fun s => (hh s).deriv) x 0
    simp only [lift, intervalIntegral.integral_same, add_zero, Complex.exp_neg, Complex.exp_log (hn 0),
      mul_inv_cancel₀ (hn 0)] at hc
    exact ((mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp hc).symm

/-- Rotation increment of the lift of F' + iDF, in radians. -/
def turn (D : ℝ) (F : ℝ → ℝ) :=
  (lift (Z D F) (2*π)).im - (lift (Z D F) 0).im

structure Phase (D : ℝ) (F : ℝ → ℝ) (p : ℝ) (A L : ℝ → ℝ) : Prop where
  smA : ContDiff ℝ ∞ A
  smL : ContDiff ℝ ∞ L
  step : ∀ x, A (x + 2*π) = A x + p
  per : Periodic L (2*π)
  cos : ∀ x, deriv F x = Real.exp (L x)*Real.cos (A x)
  sin : ∀ x, D*F x = Real.exp (L x)*Real.sin (A x)

theorem Hyper.phase (h : Hyper D F) : ∃ A L, Phase D F (turn D F) A L := by
  let z := Z D F
  let g := lift z
  obtain ⟨hs,he,hd⟩ := lift_spec h.smoothZ h.nz
  have hc (x : ℝ) : HasDerivAt (fun s => g (s+2*π) - g s) 0 x := by
    have hh := (hd (x+2*π)).comp_add_const x (2*π)
    convert hh.sub (hd x) using 1
    rw [h.perZ x, per_deriv h.perZ x]
    ring
  refine ⟨fun x => (g x).im, fun x => (g x).re,
    Complex.imCLM.contDiff.comp hs, Complex.reCLM.contDiff.comp hs, ?_, ?_, ?_, ?_⟩
  · intro x
    have hv := is_const_of_deriv_eq_zero (fun s => (hc s).differentiableAt)
      (fun s => (hc s).deriv) x 0
    have hi := congrArg Complex.im hv
    simp only [zero_add, Complex.sub_im] at hi
    exact (sub_eq_iff_eq_add'.mp hi)
  · intro x
    have hn := congrArg norm ((he (x + 2*π)).trans ((h.perZ x).trans (he x).symm))
    rw [Complex.norm_exp, Complex.norm_exp] at hn
    exact Real.exp_injective hn
  · intro x
    simpa [Z, Complex.exp_re, g, z] using congrArg Complex.re (he x).symm
  · intro x
    simpa [Z, Complex.exp_im, g, z] using congrArg Complex.im (he x).symm


theorem diff {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := ((contDiff_infty_iff_deriv.mp h).1 x).hasDerivAt

variable {p : ℝ} {A L : ℝ → ℝ}

theorem Phase.eqn (h : Phase D F p A L) (hf : ContDiff ℝ ∞ F) (x : ℝ) :
    deriv L x * Real.sin (A x) + Real.cos (A x) * deriv A x = D * Real.cos (A x) := by
  have hh := (diff hf x).const_mul D
  rw [funext h.sin] at hh
  have hw := ((diff h.smL x).exp.mul (diff h.smA x).sin).unique hh
  rw [h.cos] at hw
  apply mul_left_cancel₀ (Real.exp_ne_zero (L x))
  linear_combination hw

theorem Phase.det_formula (h : Phase D F p A L) (hf : ContDiff ℝ ∞ F) (x : ℝ) :
    det D F x = (D-1)*Real.exp (L x)^2*(1-deriv A x) := by
  have hv : deriv (deriv F) x =
      Real.exp (L x)*deriv L x*Real.cos (A x) + Real.exp (L x)*(-Real.sin (A x)*deriv A x) := by
    calc
      _ = deriv (fun s => Real.exp (L s) * Real.cos (A s)) x := by rw [← funext h.cos]
      _ = _ := ((diff h.smL x).exp.mul (diff h.smA x).cos).deriv
  unfold det
  rw [show D*(D-1)*F x = (D-1)*(D*F x) by ring, hv, h.sin, h.cos]
  linear_combination (D-1)*Real.exp (L x)^2*Real.cos (A x)*(h.eqn hf x) +
    (D-1)*Real.exp (L x)^2*(1-deriv A x)*(Real.sin_sq_add_cos_sq (A x))

theorem Phase.fast (h : Phase D F p A L) (hf : Hyper D F) (hD : 1 < D) (x : ℝ) :
    1 < deriv A x := by
  have hn := hf.neg x
  rw [h.det_formula hf.sm] at hn
  by_contra! hle
  exact hn.not_ge (mul_nonneg (mul_nonneg (sub_nonneg.mpr hD.le)
    (sq_nonneg _)) (sub_nonneg.mpr hle))

theorem turn_integral (h : Hyper D F) : ∃ m : ℤ, turn D F = m*(2*π) := by
  obtain ⟨_,he,_⟩ := lift_spec h.smoothZ h.nz
  have hz : Complex.exp (lift (Z D F) (2*π)) = Complex.exp (lift (Z D F) 0) := by
    rw [he, he]
    simpa using h.perZ 0
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hz
  refine ⟨m,?_⟩
  unfold turn
  rw [hm]
  simp

theorem Phase.large_period (h : Phase D F p A L) (hf : Hyper D F) (hD : 1 < D) :
    2*π < p := by
  have hinc : StrictMono (fun x => A x - x) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [((diff h.smA x).fun_sub (hasDerivAt_id' x)).deriv]
    exact sub_pos.mpr (h.fast hf hD x)
  have := hinc (show 0 < 2*π by positivity)
  have hx := h.step 0
  rw [zero_add] at hx
  linarith

theorem turn_ge_two (h : Hyper D F) (hD : 1 < D) :
    ∃ m : ℤ, 2 ≤ m ∧ turn D F = m*(2*π) := by
  obtain ⟨A,L,hp⟩ := h.phase
  obtain ⟨m,hm⟩ := turn_integral h
  refine ⟨m,?_,hm⟩
  have hv := hp.large_period h hD
  rw [hm] at hv
  have hk : (1:ℝ) < m := (lt_mul_iff_one_lt_left (by positivity : 0 < 2*π)).mp hv
  have hi : (1:ℤ) < m := by exact_mod_cast hk
  omega

theorem step_bij {f : ℝ → ℝ} {a b : ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ x, 0 < deriv f x) (hb : 0 < b) (hs : ∀ x, f (x+a) = f x + b) :
    Bijective f := by
  have hm := strictMono_of_deriv_pos hd
  have hn (n : ℕ) (x : ℝ) : f (x + n*a) = f x + n*b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hs, ih]
      ring
  refine ⟨hm.injective, hf.continuous.surjective (hm.monotone.tendsto_atTop_atTop ?_)
    (hm.monotone.tendsto_atBot_atBot ?_)⟩
  · intro y
    obtain ⟨n,h⟩ := exists_nat_gt ((y - f 0) / b)
    specialize hn n 0
    rw [zero_add] at hn
    refine ⟨n*a, ?_⟩
    linarith [(div_lt_iff₀ hb).mp h]
  · intro y
    obtain ⟨n,h⟩ := exists_nat_gt ((f 0 - y) / b)
    specialize hn n (-(n*a))
    rw [neg_add_cancel] at hn
    refine ⟨-(n*a), ?_⟩
    linarith [(div_lt_iff₀ hb).mp h]

theorem inv_facts {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ x, 0 < deriv f x)
    (hb : Bijective f) :
    ContDiff ℝ ∞ (invFun f) ∧ ∀ x, HasDerivAt (invFun f) (deriv f (invFun f x))⁻¹ x := by
  let e := (StrictMono.orderIsoOfSurjective f (strictMono_of_deriv_pos hd) hb.2).toHomeomorph
  have he : (e : ℝ → ℝ) = f := rfl
  have hi : invFun f = (e.symm : ℝ → ℝ) := by
    ext x
    apply hb.1
    rw [invFun_eq (hb.2 x)]
    exact (e.apply_symm_apply x).symm
  have hs : ContDiff ℝ ∞ (invFun f) := by
    rw [hi]
    exact e.contDiff_symm_deriv (fun x => (hd x).ne') (diff hf) hf
  exact ⟨hs, fun x => HasDerivAt.of_local_left_inverse hs.continuous.continuousAt
    (diff hf _) (hd _).ne' (Eventually.of_forall (fun t => invFun_eq (hb.2 t)))⟩

/-- Smooth inverse phase data, with log radius in the new coordinates. -/
structure Data (D p : ℝ) (u l : ℝ → ℝ) : Prop where
  smu : ContDiff ℝ ∞ u
  sml : ContDiff ℝ ∞ l
  step : ∀ s, u (s+p) = u s + 2*π
  per : Periodic l p
  pos : ∀ s, 0 < deriv u s
  small : ∀ s, deriv u s < 1
  eqn : ∀ s, Real.sin s * deriv l s = (D*deriv u s - 1)*Real.cos s

def rebuild (D : ℝ) (u l : ℝ → ℝ) (x : ℝ) :=
  Real.exp (l (invFun u x)) * Real.sin (invFun u x) / D

theorem Hyper.to_data (h : Hyper D F) (hD : 1 < D) :
    ∃ u l, Data D (turn D F) u l ∧ rebuild D u l = F := by
  obtain ⟨A,L,hp⟩ := h.phase
  have apos (x : ℝ) : 0 < deriv A x := zero_lt_one.trans (hp.fast h hD x)
  have ab := step_bij hp.smA apos ((by positivity : 0 < 2*π).trans (hp.large_period h hD)) hp.step
  obtain ⟨sm,di⟩ := inv_facts hp.smA apos ab
  have hinv (x : ℝ) := invFun_eq (ab.2 x)
  have ds (s : ℝ) : invFun A (s + turn D F) = invFun A s + 2*π := by
    apply ab.1
    rw [hinv, hp.step, hinv]
  refine ⟨invFun A, L ∘ invFun A, ⟨sm, hp.smL.comp sm, ds, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun s => by rw [comp_apply,comp_apply,ds,hp.per _]
  · intro s
    rw [(di _).deriv]
    exact inv_pos.mpr (apos _)
  · intro s
    rw [(di _).deriv]
    exact inv_lt_one_of_one_lt₀ (hp.fast h hD _)
  · intro s
    rw [((diff hp.smL _).comp s (di s)).deriv, (di s).deriv]
    have he := hp.eqn h.sm (invFun A s)
    rw [hinv] at he
    have := (apos (invFun A s)).ne'
    field_simp
    linarith
  · ext x
    have hv : invFun (invFun A) x = A x := by
      have hc := invFun_eq (invFun_surjective ab.1 x)
      exact (hinv _).symm.trans (congrArg A hc)
    rw [rebuild, hv, comp_apply, leftInverse_invFun ab.1 x, ← hp.sin]
    have : D ≠ 0 := by linarith
    field_simp

variable {u l v k : ℝ → ℝ}

theorem Data.bij (h : Data D p u l) : Bijective u :=
  step_bij h.smu h.pos (by positivity) h.step

theorem Data.phase (h : Data D p u l) (hD : 1 < D) :
    Phase D (rebuild D u l) p (invFun u) (l ∘ invFun u) := by
  obtain ⟨sm,di⟩ := inv_facts h.smu h.pos h.bij
  have hn : D ≠ 0 := by linarith
  have hi (y : ℝ) := invFun_eq (h.bij.2 y)
  have hs (x : ℝ) : invFun u (x+2*π) = invFun u x + p := by
    apply h.bij.1
    rw [hi, h.step, hi]
  refine ⟨sm,h.sml.comp sm,hs,?_,?_,?_⟩
  · exact fun s => by rw [comp_apply,comp_apply,hs,h.per _]
  · intro x
    have hc := (((diff h.sml _).comp x (di x)).exp.fun_mul (di x).sin).div_const D
    change deriv (fun s => Real.exp ((l ∘ invFun u) s) * Real.sin (invFun u s) / D) x = _
    rw [hc.deriv]
    have := (h.pos (invFun u x)).ne'
    field_simp
    linear_combination h.eqn (invFun u x)
  · intro x
    rw [rebuild,comp_apply]
    field_simp

theorem Data.rebuild_hyper (h : Data D p u l) (hD : 1 < D) (hm : ∃ m : ℤ, p = m*(2*π)) :
    Hyper D (rebuild D u l) := by
  have ha := h.phase hD
  have hs : ContDiff ℝ ∞ (rebuild D u l) :=
    (ha.smL.exp.mul ha.smA.sin).div_const D
  refine ⟨hs, ?_, ?_⟩
  · intro x
    obtain ⟨m,he⟩ := hm
    rw [rebuild,rebuild,ha.step,h.per _,he, Real.sin_add_int_mul_two_pi]
  · intro x
    rw [ha.det_formula hs]
    have hi := (inv_facts h.smu h.pos h.bij).2 x
    rw [hi.deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hD) (sq_pos_of_pos (Real.exp_pos _)))
      (sub_neg.mpr ((one_lt_inv₀ (h.pos _)).mpr (h.small _)))


def blend (t : ℝ) (u v : ℝ → ℝ) (x : ℝ) := (1-t)*u x + t*v x

theorem blend_deriv (t : ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    deriv (blend t u v) x = (1-t)*deriv u x + t*deriv v x :=
  (((diff hu x).const_mul (1-t)).fun_add ((diff hv x).const_mul t)).deriv

theorem blend_pos {t a b : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1-t)*a + t*b := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]; simpa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos h hb)

theorem Data.blend_valid (h : Data D p u l) (g : Data D p v k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Data D p (blend t u v) (blend t l k) := by
  refine ⟨(contDiff_const.mul h.smu).add (contDiff_const.mul g.smu),
    (contDiff_const.mul h.sml).add (contDiff_const.mul g.sml), ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    simp only [blend,h.step,g.step]; ring
  · exact fun s => by simp only [blend,h.per s,g.per s]
  · intro s
    rw [blend_deriv t h.smu g.smu]
    exact blend_pos ht (h.pos s) (g.pos s)
  · intro s
    rw [blend_deriv t h.smu g.smu]
    linarith [blend_pos ht (sub_pos.mpr (h.small s)) (sub_pos.mpr (g.small s))]
  · intro s
    rw [blend_deriv t h.smu g.smu, blend_deriv t h.sml g.sml]
    linear_combination (1-t)*h.eqn s + t*g.eqn s

/-- Smooth dependence of inverses of smoothly varying real diffeomorphisms. -/
theorem inverse_family {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (fun w : ℝ × ℝ => f w.1 w.2))
    (hb : ∀ t, Bijective (f t)) (hd : ∀ t x, 0 < deriv (f t) x) :
    ContDiff ℝ ∞ (fun w : ℝ × ℝ => invFun (f w.1) w.2) := by
  let T (w : ℝ × ℝ) := (w.1, f w.1 w.2)
  let S (w : ℝ × ℝ) := (w.1, invFun (f w.1) w.2)
  have st : LeftInverse S T := fun w => Prod.ext rfl (leftInverse_invFun (hb w.1).1 _)
  have ts : LeftInverse T S := fun w => Prod.ext rfl (invFun_eq ((hb w.1).2 _))
  have hs : ContDiff ℝ ∞ T := contDiff_fst.prodMk hf
  suffices ContDiff ℝ ∞ S from this.snd
  apply contDiff_iff_contDiffAt.mpr
  intro w
  obtain ⟨⟨t,x⟩,rfl⟩ := ts.surjective w
  let d := fderiv ℝ T (t,x)
  have hh : HasFDerivAt T d (t,x) := (hs.differentiable (by simp) _).hasFDerivAt
  have hd0 : LinearMap.ker d.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,b⟩ he
    change d (a,b) = 0 at he
    have ha : a = 0 := by
      have hw : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp d = ContinuousLinearMap.fst ℝ ℝ ℝ :=
        hh.fst.unique hasFDerivAt_fst
      have hj := DFunLike.congr_fun hw (a,b)
      change (d (a,b)).1 = a at hj
      rw [he] at hj
      exact hj.symm
    subst a
    have hw : (d (0,1)).2 = deriv (f t) x := by
      exact (hh.snd.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).deriv.symm
    have hz : b * deriv (f t) x = 0 := by
      rw [← hw]
      change (b • d (0,1)).2 = 0
      rw [← map_smul]
      simpa using congrArg Prod.snd he
    have hb' := (mul_eq_zero.mp hz).resolve_right (hd t x).ne'
    rw [hb']; rfl
  have hd1 : LinearMap.range d.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hd0))
  let e := ContinuousLinearEquiv.ofBijective d hd0 hd1
  have he : HasFDerivAt T (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t,x) := hh
  have hc : ContDiffAt ℝ ∞ T (t,x) := hs.contDiffAt
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  apply (hc.to_localInverse he h1).congr_of_eventuallyEq
  have hright : ∀ᶠ y in 𝓝 (T (t,x)), T (hc.localInverse he h1 y) = y :=
    (hc.hasStrictFDerivAt' he h1).eventually_right_inverse
  filter_upwards [hright] with y hy
  exact st.injective ((ts y).trans hy.symm)

def time (t : ℝ) : ℝ := Real.sin (π/2*t)^2

theorem time_mem (t : ℝ) : time t ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

theorem time_sm : ContDiff ℝ ∞ time := by unfold time; fun_prop

theorem blend_sm (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun w : ℝ × ℝ => blend (time w.1) u v w.2) := by
  have hh := time_sm.comp (contDiff_fst (F := ℝ))
  exact ((contDiff_const.sub hh).mul (hu.comp contDiff_snd)).add
    (hh.mul (hv.comp contDiff_snd))

/-- A smooth homotopy on the entire parameter line, with the required endpoints at 0 and 1. -/
def JoinedSmooth (D : ℝ) (F G : ℝ → ℝ) : Prop :=
  ∃ h : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun w : ℝ × ℝ => h w.1 w.2) ∧
    h 0 = F ∧ h 1 = G ∧ ∀ t, Hyper D (h t)

theorem join_of_turn (hD : 1 < D) (hF : Hyper D F) (hG : Hyper D G)
    (he : turn D F = turn D G) : JoinedSmooth D F G := by
  obtain ⟨u,l,h,rfl'⟩ := hF.to_data hD
  obtain ⟨v,k,g,rfl''⟩ := hG.to_data hD
  rw [← he] at g
  let f (t : ℝ) := blend (time t) u v
  let m (t : ℝ) := blend (time t) l k
  have hd (t : ℝ) : Data D (turn D F) (f t) (m t) := h.blend_valid g (time_mem t)
  have hi := inverse_family (f := f) (blend_sm h.smu g.smu)
    (fun t => (hd t).bij) (fun t => (hd t).pos)
  refine ⟨fun t => rebuild D (f t) (m t), ?_, ?_, ?_,
    fun t => (hd t).rebuild_hyper hD (turn_integral hF)⟩
  · have hs := (blend_sm h.sml g.sml).comp (contDiff_fst.prodMk hi)
    exact (hs.exp.mul hi.sin).div_const D
  · have ha : f 0 = u := by ext x; simp [f,blend,time]
    have hb : m 0 = l := by ext x; simp [m,blend,time]
    dsimp only
    rw [ha,hb,rfl']
  · have ha : f 1 = v := by ext x; simp [f,blend,time]
    have hb : m 1 = k := by ext x; simp [m,blend,time]
    dsimp only
    rw [ha,hb,rfl'']

#print axioms turn_ge_two
#print axioms join_of_turn

end ArnoldHyper
