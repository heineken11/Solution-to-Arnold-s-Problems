import HyperbolicExponential
import HyperRetract
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Mean alignment of the exponential profile. The formula for the offset in
the original angular variable makes it independent of the phase lift. -/
noncomputable section
namespace ArnoldHyper.MeanAlign
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff
open Deform (sqR speed logR speed_eq logR_eq sqR_eq sqR_pos speed_fam logR_fam sqR_fam fc)

def profile (D : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  (D*F x)*(D*F x)*(sqR D F x)⁻¹
def slope (D c : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  ExpModel.W D c (profile D F x) * speed D F x
def aim (D c : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  D/2 * ExpModel.prim (dslope (ExpModel.W D c) 0) (profile D F x) - ExpModel.avg (ExpModel.L₀ D c)
def arc (D c : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  ∫ s in (0:ℝ)..x, slope D c F s
def corr (D c p : ℝ) (F : ℝ → ℝ) :=
  (∫ x in (0:ℝ)..(2*π), (x-arc D c F x) * speed D F x) / p
def coord (D c p t : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  (1-t)*x + t*(arc D c F x + corr D c p F)
def value (D c t : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  F x * Real.exp (t*(aim D c F x - logR D F x))
def deform (D c p t : ℝ) (F : ℝ → ℝ) (y : ℝ) :=
  value D c t F (invFun (coord D c p t F) y)
def offset (D c p : ℝ) (u : ℝ → ℝ) :=
  (∫ s in (0:ℝ)..p, u s - ExpModel.u D c s) / p
def aligned (D c p : ℝ) (u : ℝ → ℝ) (s : ℝ) :=
  ExpModel.u D c s + offset D c p u

variable {D c p t : ℝ} {F A L u l : ℝ → ℝ}

theorem profile_eq (h : Phase D F p A L) (x : ℝ) :
    profile D F x = Real.sin (A x)^2 := by
  rw [profile,sqR_eq h,h.sin]
  have he := Real.exp_ne_zero (L x)
  field_simp

theorem aim_eq (h : Phase D F p A L) (c x : ℝ) :
    aim D c F x = ExpModel.L D c (A x) := by
  rw [aim,profile_eq h]
  rfl

theorem slope_eq (hD : 1 < D) (hf : Hyper D F) (h : Phase D F p A L)
    (c x : ℝ) : slope D c F x = ExpModel.w D c (A x) * deriv A x := by
  rw [slope,profile_eq h,speed_eq hD hf h]
  rfl

theorem arc_eq (hD : 1 < D) (hf : Hyper D F) (h : Phase D F p A L)
    (c x : ℝ) :
    arc D c F x = ExpModel.u D c (A x) - ExpModel.u D c (A 0) := by
  have he : slope D c F = fun s => ExpModel.w D c (A s) * deriv A s :=
    funext (slope_eq hD hf h c)
  rw [arc,he]
  have hc : Continuous (fun s => ExpModel.w D c (A s) * deriv A s) :=
    ((ExpModel.w_smooth hD c).continuous.comp h.smA.continuous).mul
      (contDiff_infty_iff_deriv.mp h.smA).2.continuous
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ExpModel.u D c ∘ A)
    (fun s _ => (ExpModel.u_deriv hD c (A s)).comp s (diff h.smA s)) (hc.intervalIntegrable _ _)

/-- The target translation is exactly the mean of u(s)-s/m over the phase period. -/
theorem offset_eq {m : ℤ} (hD : 1 < D) (hc : ExpModel.mean D c = 1/m)
    (h : Data D (m*(2*π)) u l) :
    offset D c (m*(2*π)) u = (∫ s in (0:ℝ)..(m*(2*π)), u s - s/m) / (m*(2*π)) := by
  have hh := ExpModel.p_smooth hD c
  have he := (ExpModel.p_per hD c).intervalIntegral_add_zsmul_eq (2*m) 0
    (fun a b => hh.continuous.intervalIntegrable a b)
  have hz : (∫ s in (0:ℝ)..π, ExpModel.p D c s) = 0 :=
    (div_eq_zero_iff.mp (ExpModel.p_avg hD c)).resolve_right pi_ne_zero
  rw [zero_add,zero_add,zsmul_eq_mul,hz,smul_zero] at he
  rw [show (↑(2*m:ℤ):ℝ)*π = m*(2*π) by push_cast; ring] at he
  have hfun (s : ℝ) : u s - ExpModel.u D c s = u s - s/m - ExpModel.p D c s := by
    rw [ExpModel.u,hc]; ring
  unfold offset
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub (f := fun s : ℝ => u s - s/m)
    ((h.smu.continuous.sub (continuous_id.div_const _)).intervalIntegrable _ _)
    (hh.continuous.intervalIntegrable _ _),he,sub_zero]

theorem corr_eq (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π)) (hp0 : p ≠ 0)
    (h : Data D p u l) (g : Data D p (ExpModel.u D c) (ExpModel.L D c)) :
    corr D c p (rebuild D u l) = offset D c p u + ExpModel.u D c (invFun u 0) := by
  let A := invFun u
  let U := ExpModel.u D c
  let B (s : ℝ) := u s - U s + U (A 0)
  have hc : Continuous B := (h.smu.continuous.sub g.smu.continuous).add continuous_const
  have hper : Periodic B p := by
    intro x
    unfold B U
    rw [h.step,g.step]
    ring
  have hf := h.rebuild_hyper hD hp
  have hs := h.phase hD
  have he (x : ℝ) : (x-arc D c (rebuild D u l) x) * speed D (rebuild D u l) x =
      (B ∘ A) x * deriv A x := by
    rw [arc_eq hD hf hs,speed_eq hD hf hs]
    simp only [B,A,U,comp_apply,invFun_eq (h.bij.2 x)]
    ring
  have hi := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 2*π) (g := B)
    (fun x _ => diff hs.smA x) (contDiff_infty_iff_deriv.mp hs.smA).2.continuous.continuousOn hc
  change (∫ x in (0:ℝ)..(2*π), (B ∘ A) x * deriv A x) = ∫ s in A 0..A (2*π), B s at hi
  have ha : A (2*π) = A 0+p := by simpa only [zero_add] using hs.step 0
  unfold corr
  simp_rw [he]
  rw [hi,ha,hper.intervalIntegral_add_eq _ 0,zero_add]
  unfold B
  rw [intervalIntegral.integral_add ((h.smu.continuous.sub g.smu.continuous).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  unfold offset U A
  field_simp

theorem aligned_shift (g : Data D p (ExpModel.u D c) (ExpModel.L D c)) (u : ℝ → ℝ) :
    aligned D c p u = shift (ExpModel.u D c) (invFun (ExpModel.u D c) (-offset D c p u)) := by
  funext s
  rw [aligned,shift,invFun_eq (g.bij.2 _),sub_neg_eq_add]

theorem aligned_valid (g : Data D p (ExpModel.u D c) (ExpModel.L D c)) (u : ℝ → ℝ) :
    Data D p (aligned D c p u) (ExpModel.L D c) := by
  rw [aligned_shift g]
  exact g.shift_valid _

theorem aligned_fixed (D c : ℝ) (hp0 : p ≠ 0) (s : ℝ) :
    aligned D c p (shift (ExpModel.u D c) s) = shift (ExpModel.u D c) s := by
  have he (y : ℝ) : shift (ExpModel.u D c) s y - ExpModel.u D c y = -ExpModel.u D c s := by
    unfold shift
    ring
  funext y
  unfold aligned offset
  simp_rw [he]
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,shift]
  field_simp
  ring

theorem coord_formula (hD : 1 < D) (hp : ∃ m : ℤ, p = m*(2*π)) (hp0 : p ≠ 0)
    (h : Data D p u l) (g : Data D p (ExpModel.u D c) (ExpModel.L D c)) (t : ℝ) :
    coord D c p t (rebuild D u l) = blend t u (aligned D c p u) ∘ invFun u := by
  ext x
  rw [coord,arc_eq hD (h.rebuild_hyper hD hp) (h.phase hD),corr_eq hD hp hp0 h g,
    comp_apply,blend,invFun_eq (h.bij.2 x),aligned]
  ring

#print axioms offset_eq
#print axioms coord_formula
end ArnoldHyper.MeanAlign
