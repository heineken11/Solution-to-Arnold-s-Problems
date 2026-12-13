import HyperFamily

/-! # A global deformation formula without a choice of argument branch

Move the reparametrization by linear interpolation with a model determined by the
argument at the origin. Both the new coordinate and the new ordinate have formulas
in terms of F, F' and F'' only, so the resulting deformation is continuous for the
smooth topology even at jumps of any chosen logarithm.
-/
noncomputable section
namespace ArnoldHyper.Deform
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff

def sqR (D : ℝ) (F : ℝ → ℝ) (x : ℝ) := deriv F x * deriv F x + (D*F x)*(D*F x)
def logR (D : ℝ) (F : ℝ → ℝ) (x : ℝ) := (1/2:ℝ) * Real.log (sqR D F x)
def speed (D : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  1 - det D F x * ((D-1) * sqR D F x)⁻¹
def profile (D : ℝ) (n : ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  1 + (n : ℝ)*((D*F x)*(D*F x)*(sqR D F x)⁻¹)
def slope (D a : ℝ) (n : ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  (a + (1/D-a)*(profile D n F x)⁻¹) * speed D F x
def aim (D a : ℝ) (n : ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  ((D*a-1)/2) * Real.log (profile D n F x)
def coord (D a : ℝ) (n : ℕ) (t : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  (1-t)*x + t*(∫ s in (0:ℝ)..x, slope D a n F s)
def value (D a : ℝ) (n : ℕ) (t : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  F x * Real.exp (t*(aim D a n F x - logR D F x))
def deform (D a : ℝ) (n : ℕ) (t : ℝ) (F : ℝ → ℝ) (y : ℝ) :=
  value D a n t F (invFun (coord D a n t F) y)

variable {D p : ℝ} {F A L : ℝ → ℝ}

theorem sqR_eq (h : Phase D F p A L) (x : ℝ) :
    sqR D F x = Real.exp (L x)^2 := by
  rw [sqR,h.cos,h.sin]
  linear_combination Real.exp (L x)^2 * Real.sin_sq_add_cos_sq (A x)

theorem sqR_pos (hf : Hyper D F) (x : ℝ) : 0 < sqR D F x := by
  obtain ⟨_,_,h⟩ := hf.phase
  rw [sqR_eq h]
  positivity

theorem logR_eq (h : Phase D F p A L) (x : ℝ) : logR D F x = L x := by
  rw [logR, sqR_eq h, sq, ← exp_add, log_exp]
  ring

theorem speed_eq (hD : 1 < D) (hf : Hyper D F) (h : Phase D F p A L) (x : ℝ) :
    speed D F x = deriv A x := by
  rw [speed, h.det_formula hf.sm, sqR_eq h]
  have h0 := (sub_pos.mpr hD).ne'
  have he := Real.exp_ne_zero (L x)
  field_simp
  ring

theorem profile_eq (h : Phase D F p A L) (n : ℕ) (x : ℝ) :
    profile D n F x = Model.Q n (A x) := by
  rw [profile,sqR_eq h,h.sin,Model.Q]
  have he := Real.exp_ne_zero (L x)
  field_simp

theorem profile_pos (hf : Hyper D F) (n : ℕ) (x : ℝ) : 0 < profile D n F x := by
  obtain ⟨_,_,h⟩ := hf.phase
  rw [profile_eq h]
  exact Model.q_pos _ _

theorem slope_eq (hD : 1 < D) (hf : Hyper D F) (h : Phase D F p A L)
    (a : ℝ) (n : ℕ) (x : ℝ) :
    slope D a n F x = Model.w D a n (A x) * deriv A x := by
  rw [slope,profile_eq h,speed_eq hD hf h]
  rfl

theorem slope_integral (hD : 1 < D) (hf : Hyper D F) (h : Phase D F p A L)
    (a : ℝ) (n : ℕ) (x : ℝ) :
    (∫ s in (0:ℝ)..x, slope D a n F s) = Model.u D a n (A x) - Model.u D a n (A 0) := by
  have he : slope D a n F = fun s => Model.w D a n (A s) * deriv A s :=
    funext (slope_eq hD hf h a n)
  rw [he]
  have hc : Continuous (fun s => Model.w D a n (A s) * deriv A s) :=
    ((Model.w_sm D a n).continuous.comp h.smA.continuous).mul
      (contDiff_infty_iff_deriv.mp h.smA).2.continuous
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Model.u D a n ∘ A)
    (fun s _ => (Model.du D a n (A s)).comp s (diff h.smA s)) (hc.intervalIntegrable _ _)

variable {X : Type} [TopologicalSpace X] {f : X → ℝ → ℝ} {t : X → ℝ}

theorem fc (c : ℝ) : Family (fun _ : X => fun _ => c) :=
  family_const continuous_const

theorem sqR_fam (D : ℝ) (hf : Family f) : Family (fun x => sqR D (f x)) :=
  (hf.der.mul hf.der).add (((fc D).mul hf).mul ((fc D).mul hf))

theorem logR_fam (hf : Family f) (hy : ∀ x, Hyper D (f x)) :
    Family (fun x => logR D (f x)) :=
  (fc (1/2)).mul ((sqR_fam D hf).log (fun x y => (sqR_pos (hy x) y).ne'))

theorem det_fam (D : ℝ) (hf : Family f) : Family (fun x => det D (f x)) := by
  have h := (fc (D-1)).mul hf.der
  have hg := (((fc (D*(D-1))).mul hf).mul (hf.der.der.add ((fc D).mul hf))).sub (h.mul h)
  unfold det
  simpa only [df, sq] using hg

theorem speed_fam (hD : 1 < D) (hf : Family f) (hy : ∀ x, Hyper D (f x)) :
    Family (fun x => speed D (f x)) :=
  (fc 1).sub ((det_fam D hf).mul (((fc (D-1)).mul (sqR_fam D hf)).inv
    (fun x y => mul_ne_zero (sub_pos.mpr hD).ne' (sqR_pos (hy x) y).ne')))

theorem profile_fam (hf : Family f) (hy : ∀ x, Hyper D (f x)) (n : ℕ) :
    Family (fun x => profile D n (f x)) :=
  (fc 1).add ((fc (n:ℝ)).mul ((((fc D).mul hf).mul ((fc D).mul hf)).mul
    ((sqR_fam D hf).inv (fun x y => (sqR_pos (hy x) y).ne'))))

theorem slope_fam (hD : 1 < D) (hf : Family f) (hy : ∀ x, Hyper D (f x)) (a : ℝ) (n : ℕ) :
    Family (fun x => slope D a n (f x)) :=
  ((fc a).add ((fc (1/D-a)).mul ((profile_fam hf hy n).inv
    (fun x y => (profile_pos (hy x) n y).ne')))).mul (speed_fam hD hf hy)

theorem aim_fam (hf : Family f) (hy : ∀ x, Hyper D (f x)) (a : ℝ) (n : ℕ) :
    Family (fun x => aim D a n (f x)) :=
  (fc ((D*a-1)/2)).mul ((profile_fam hf hy n).log (fun x y => (profile_pos (hy x) n y).ne'))

theorem coord_fam (hD : 1 < D) (hf : Family f) (hy : ∀ x, Hyper D (f x))
    (ht : Continuous t) (a : ℝ) (n : ℕ) :
    Family (fun x => coord D a n (t x) (f x)) :=
  ((family_const (continuous_const.sub ht)).mul (family_fixed contDiff_id)).add
    ((family_const ht).mul (slope_fam hD hf hy a n).integral)

theorem value_fam (hf : Family f) (hy : ∀ x, Hyper D (f x))
    (ht : Continuous t) (a : ℝ) (n : ℕ) :
    Family (fun x => value D a n (t x) (f x)) :=
  hf.mul ((family_const ht).mul ((aim_fam hf hy a n).sub (logR_fam hf hy))).exp

end ArnoldHyper.Deform
