import TubeBase
import Rotate
import Radial
/-! Reduction of an affine moment over a tilted cap to a single interval integral. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set

lemma weight_tilt (e a b t : ℝ) (hu : a^2+b^2=1) :
    (∫ x, weight e a b t x) = ∫ x, tilted e a b t x := by
  rw [reflect12 a b hu (weight e a b t)]
  apply integral_congr_ae
  filter_upwards with x
  have hn : sq3 (a*x.1+b*x.2.1, b*x.1-a*x.2.1, x.2.2) = sq3 x := by
    unfold sq3
    dsimp
    linear_combination (x.1^2+x.2.1^2)*hu
  have hd : t + a*(1+(a*x.1+b*x.2.1)) + b*(b*x.1-a*x.2.1) = t+a+x.1 := by
    linear_combination x.1*hu
  simp only [weight, tilted, hn, hd, add_assoc]

lemma disk_slice (e a b t s : ℝ) :
    (∫ y : D2, tilted e a b t (s,y)) =
      (1+a*s)*Real.pi * max (e^2-s^2) 0 * max (t+a+s) 0 := by
  rw [← disk_affine (e^2-s^2) (1+a*s) b, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  have heq : sq3 (s,y) ≤ e^2 ↔ y.1^2+y.2^2 ≤ e^2-s^2 := by
    simp only [sq3]
    constructor <;> intro hx <;> linarith
  simp only [tilted, heq]
  split <;> simp

lemma clip_disk {e : ℝ} (he : 0 < e) (a t s : ℝ) :
    (1+a*s)*Real.pi * max (e^2-s^2) 0 * max (t+a+s) 0 =
      Real.pi * (Icc (lower e a t) e).indicator (density e a t) s := by
  by_cases hs : s ∈ Icc (lower e a t) e
  · rw [indicator_of_mem hs]
    obtain ⟨hl,hu⟩ := hs
    by_cases h : s = e
    · subst s; simp [density]
    have hlow : max (-e) (-(t+a)) ≤ s :=
      (min_le_iff.mp hl).resolve_left (not_le_of_gt (lt_of_le_of_ne hu h))
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlow
    have hpos : 0 ≤ e^2-s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ e+s by linarith)]
    rw [max_eq_left hpos, max_eq_left (show 0 ≤ t+a+s by linarith)]
    unfold density; ring
  rw [indicator_of_notMem hs, mul_zero]
  rcases le_total (e^2-s^2) 0 with h|h
  · rw [max_eq_right h]; ring
  have h' := abs_le.mp (bound2 s e he.le (by linarith))
  have hd : t+a+s ≤ 0 := by
    by_contra! hpos
    exact hs ⟨min_le_of_right_le (max_le h'.1 (by linarith)), h'.2⟩
  rw [max_eq_right hd, mul_zero]

theorem weight_cap {e : ℝ} (he : 0 < e) (a b t : ℝ) (hu : a^2+b^2=1) :
    (∫ x, weight e a b t x) = Real.pi * cap e a t := by
  rw [weight_tilt e a b t hu, Measure.volume_eq_prod ℝ D2,
      integral_prod (tilted e a b t) (tilted_integrable he a b t)]
  simp_rw [disk_slice, clip_disk he]
  rw [integral_const_mul, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, cap, intervalIntegral.integral_of_le]
  exact min_le_left _ _

#print axioms weight_cap
end Arnold1987
