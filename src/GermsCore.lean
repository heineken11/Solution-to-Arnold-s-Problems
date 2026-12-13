import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Formal one-variable jets for Arnold's Problem 1992-5. -/
set_option maxHeartbeats 600000
noncomputable section
namespace ArnoldGerms
open PowerSeries

abbrev S := PowerSeries ℂ
def comp (f g : S) : S := PowerSeries.subst g f
def Fix (f : S) : Prop := constantCoeff f = 0
def Same (n : ℕ) (f g : S) : Prop := ∀ i < n, coeff i f = coeff i g
def Tang (f : S) : Prop := Fix f ∧ coeff 1 f = 1

variable {f g x y : S} {n : ℕ}

theorem Fix.sub (h : Fix x) : HasSubst x :=
  HasSubst.of_constantCoeff_zero' h

theorem Same.weaken (h : Same n f g) {m : ℕ} (hm : m ≤ n) : Same m f g :=
  fun i hi => h i (lt_of_lt_of_le hi hm)

theorem Same.dvd (h : Same n f g) : (X : S)^n ∣ f - g :=
  X_pow_dvd_iff.mpr fun i hi => by rw [map_sub, h i hi, sub_self]

theorem pow_high (hx : Fix x) {i : ℕ} (hi : n < i) :
    coeff n (x ^ i) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hx) i) n hi

theorem pow_diag (hx : Fix x) : coeff n (x ^ n) = (coeff 1 x)^n := by
  obtain ⟨p,hp⟩ := X_dvd_iff.mpr hx
  rw [hp, mul_pow, coeff_X_pow_mul', if_pos (le_refl n), Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_pow]
  have h : coeff 1 (X * p) = constantCoeff p :=
    (coeff_succ_X_mul 0 p).trans (coeff_zero_eq_constantCoeff_apply p)
  rw [h]

theorem Fix.comp (hf : Fix f) (hx : Fix x) : Fix (ArnoldGerms.comp f x) := by
  unfold Fix ArnoldGerms.comp
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hx.sub, finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply, show constantCoeff f = 0 from hf]
  · intro j hj
    rw [pow_high hx (Nat.pos_of_ne_zero hj), smul_zero]

theorem comp_linear (f : S) (hx : Fix x) : coeff 1 (comp f x) = coeff 1 f * coeff 1 x := by
  unfold comp
  rw [coeff_subst' hx.sub, finsum_eq_single _ 1]
  · simp
  · intro j hj
    by_cases hz : j = 0
    · simp [hz, coeff_one]
    rw [pow_high hx (show 1 < j by omega), smul_zero]

theorem comp_X_left (hx : Fix x) : comp X x = x := subst_X hx.sub

theorem comp_X_right (x : S) : comp x X = x := by
  ext n
  rw [comp, coeff_subst' HasSubst.X', finsum_eq_single _ n]
  · simp
  · intro j hj
    simp [coeff_X_pow, Ne.symm hj]

theorem comp_assoc (f : S) (hx : Fix x) (hy : Fix y) :
    comp (comp f x) y = comp f (comp x y) :=
  subst_comp_subst_apply hx.sub hy.sub f

theorem comp_outer (h : Same n f g) (hx : Fix x) :
    coeff n (comp f x) - coeff n (comp g x) =
    (coeff n f - coeff n g) * (coeff 1 x)^n := by
  unfold comp
  rw [coeff_subst' hx.sub, coeff_subst' hx.sub,
      ← finsum_sub_distrib (coeff_subst_finite' hx.sub f n) (coeff_subst_finite' hx.sub g n),
      finsum_eq_single _ n]
  · rw [pow_diag hx, smul_eq_mul, smul_eq_mul, sub_mul]
  · intro j hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [h j hj, sub_self]
    rw [pow_high hx hj, smul_zero, smul_zero, sub_self]

theorem pow_agree (h : Same n x y) (hx : Fix x) (hy : Fix y) {i : ℕ} (hi : i ≠ 1) :
    coeff n (x ^ i) = coeff n (y ^ i) := by
  cases i with
  | zero => simp
  | succ k =>
    have hk : k ≠ 0 := by omega
    have d : X ^ n ∣ x ^ k - y ^ k := dvd_trans h.dvd (sub_dvd_pow_sub_pow x y k)
    have hX : X ∣ x := X_dvd_iff.mpr hx
    have hY : X ∣ y ^ k := dvd_trans (X_dvd_iff.mpr hy) (dvd_pow_self _ hk)
    have ha : X ^ (n + 1) ∣ x ^ (k + 1) - y ^ (k + 1) := by
      rw [pow_succ, show x ^ (k+1) - y ^ (k+1) =
        (x^k-y^k)*x + (x-y)*y^k by ring]
      exact dvd_add (mul_dvd_mul d hX) (mul_dvd_mul h.dvd hY)
    exact sub_eq_zero.mp ((map_sub (coeff n) _ _).symm.trans
      (X_pow_dvd_iff.mp ha n (Nat.lt_succ_self _)))

theorem comp_inner (f : S) (h : Same n x y) (hx : Fix x) (hy : Fix y) :
    coeff n (comp f x) - coeff n (comp f y) =
    coeff 1 f * (coeff n x - coeff n y) := by
  unfold comp
  rw [coeff_subst' hx.sub, coeff_subst' hy.sub,
    ← finsum_sub_distrib (coeff_subst_finite' hx.sub f n) (coeff_subst_finite' hy.sub f n),
    finsum_eq_single _ 1]
  · simp [mul_sub]
  · intro j hj
    rw [pow_agree h hx hy hj, sub_self]

theorem comp_change (h : Same n f g) (k : Same n x y) (hx : Fix x) (hy : Fix y) :
    coeff n (comp f x) - coeff n (comp g y) =
    (coeff n f - coeff n g) * (coeff 1 x)^n + coeff 1 g * (coeff n x - coeff n y) := by
  rw [← comp_outer h hx, ← comp_inner g k hx hy]
  ring

theorem Same.comp (h : Same n f g) (k : Same n x y) (hx : Fix x) (hy : Fix y) :
    Same n (ArnoldGerms.comp f x) (ArnoldGerms.comp g y) := by
  intro i hi
  apply sub_eq_zero.mp
  rw [comp_change (h.weaken hi.le) (k.weaken hi.le) hx hy, h i hi, k i hi]
  ring

theorem fixX : Fix X := constantCoeff_X
theorem tangX : Tang X := ⟨fixX, coeff_one_X⟩
theorem same_refl (n : ℕ) (f : S) : Same n f f := fun _ _ => rfl

theorem Fix.scale (hx : Fix x) (a : ℂ) : Fix (a • x) := by
  unfold Fix at *
  simp [hx]

theorem Same.scale (h : Same n x y) (a : ℂ) : Same n (a • x) (a • y) := by
  intro i hi
  simp only [coeff_smul,h i hi]

theorem comp_scale (a : ℂ) (x : S) (hy : Fix y) :
    comp (a • x) y = a • comp x y := subst_smul hy.sub a x

theorem comp_scaled_X (a : ℂ) (hx : Fix x) :
    comp (a • X) x = a • x := by rw [comp_scale a _ hx, comp_X_left hx]

theorem coeff_scale_subst (f : S) (a : ℂ) (i : ℕ) :
    coeff i (comp f (a • X)) = coeff i f * a ^ i := by
  rw [comp, coeff_subst' (fixX.scale a).sub, finsum_eq_single _ i]
  · rw [pow_diag (fixX.scale a), coeff_smul, coeff_one_X]
    simp
  · intro j hj
    rw [smul_pow, coeff_smul, coeff_X_pow, if_neg (Ne.symm hj), smul_zero, smul_zero]

#print axioms comp_change
end ArnoldGerms
