import GeneralTubeReflect

/-! Affine moments of tilted caps in dimension 1+2d. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {d : ℕ}

private theorem ball_affineD (hd : 0 < d) (c p : ℝ) (b : Transverse d) :
    (∫ y : Transverse d, if ‖y‖^2 ≤ c then p+⟪b,y⟫ else 0) =
      p * unitBallD d * (max c 0)^d := by
  by_cases hc : 0 ≤ c
  · let S := closedBall (0 : Transverse d) (Real.sqrt c)
    have hS (y : Transverse d) : y ∈ S ↔ ‖y‖^2 ≤ c := by
      rw [mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg y) hc]
    have hk : IsCompact S := isCompact_closedBall _ _
    have hv : volume.real S = c^d * unitBallD d := by
      rw [Measure.addHaar_real_closedBall' volume _ (Real.sqrt_nonneg c),
        finrank_euclideanSpace_fin, pow_mul, Real.sq_sqrt hc]
      rfl
    let g : Transverse d → ℝ := S.indicator (fun y => ⟪b,y⟫)
    have hg : Integrable g :=
      (ContinuousOn.integrableOn_compact hk
        (by fun_prop : ContinuousOn (fun y : Transverse d => ⟪b,y⟫) S)).integrable_indicator
        hk.measurableSet
    have hg0 : (∫ y, g y) = 0 := by
      have hh : (∫ y, g y) = -(∫ y, g y) := by
        rw [← integral_neg, ← integral_neg_eq_self g volume]
        apply integral_congr_ae
        filter_upwards with y
        by_cases hy : ‖y‖^2 ≤ c <;> simp [g, hS, hy]
      linarith
    have hp : Integrable (S.indicator (fun _ => p)) :=
      (continuous_const.continuousOn.integrableOn_compact hk).integrable_indicator hk.measurableSet
    calc
      _ = ∫ y, S.indicator (fun _ => p) y + g y := by
        apply integral_congr_ae
        filter_upwards with y
        simp [g, Set.indicator, hS, ite_add_ite]
      _ = _ := by
        rw [integral_add hp hg, hg0, add_zero, integral_indicator hk.measurableSet,
          setIntegral_const, hv, smul_eq_mul, max_eq_left hc]
        ring
  · have hh (y : Transverse d) : ¬ ‖y‖^2 ≤ c := fun h => hc ((sq_nonneg _).trans h)
    simp [hh, max_eq_right (not_le.mp hc).le, zero_pow hd.ne']

def weightD (e a : ℝ) (b : Transverse d) (t : ℝ) (w : ℝ × Transverse d) : ℝ :=
  if w.1^2 + ‖w.2‖^2 ≤ e^2 then
    (1+w.1) * max (t + a*(1+w.1) + ⟪b,w.2⟫) 0 else 0

def tiltedD (e a : ℝ) (b : Transverse d) (t : ℝ) (w : ℝ × Transverse d) : ℝ :=
  if w.1^2 + ‖w.2‖^2 ≤ e^2 then
    (1 + a*w.1 + ⟪b,w.2⟫) * max (t+a+w.1) 0 else 0

private lemma unit_boundD {e : ℝ} (he : 0 < e) (w : ℝ × Transverse d)
    (h : w.1^2 + ‖w.2‖^2 ≤ e^2) : ‖w‖ ≤ e := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (bound2 _ _ he.le (by linarith [sq_nonneg ‖w.2‖]))
    (le_of_sq_le_sq (by linarith [sq_nonneg w.1]) he.le)

lemma weight_integrableD {e : ℝ} (he : 0 < e) (a : ℝ) (b : Transverse d) (t : ℝ) :
    Integrable (weightD e a b t) := by
  apply ind_integrable (fun w : ℝ × Transverse d => w.1^2+‖w.2‖^2 ≤ e^2)
    (fun w => (1+w.1) * max (t + a*(1+w.1) + ⟪b,w.2⟫) 0) e
  · exact isClosed_le (by fun_prop) continuous_const
  · exact unit_boundD he
  · fun_prop

lemma tilted_integrableD {e : ℝ} (he : 0 < e) (a : ℝ) (b : Transverse d) (t : ℝ) :
    Integrable (tiltedD e a b t) := by
  apply ind_integrable (fun w : ℝ × Transverse d => w.1^2+‖w.2‖^2 ≤ e^2)
    (fun w => (1+a*w.1+⟪b,w.2⟫)*max (t+a+w.1) 0) e
  · exact isClosed_le (by fun_prop) continuous_const
  · exact unit_boundD he
  · fun_prop

lemma weight_tiltD (e a : ℝ) (b : Transverse d) (t : ℝ) (hu : a^2+‖b‖^2=1) :
    (∫ w, weightD e a b t w) = ∫ w, tiltedD e a b t w := by
  rw [integral_reflectD a b hu (weightD e a b t)]
  apply integral_congr_ae
  filter_upwards with w
  simp only [weightD, tiltedD, reflect_square a b hu]
  have hx := reflect_first a b hu w.1 w.2
  rw [mul_add a 1, mul_one, ← add_assoc t, add_assoc (t+a), hx, ← add_assoc 1]

lemma ball_sliceD (hd : 0 < d) (e a : ℝ) (b : Transverse d) (t s : ℝ) :
    (∫ y : Transverse d, tiltedD e a b t (s,y)) =
      (1+a*s)*unitBallD d * (max (e^2-s^2) 0)^d * max (t+a+s) 0 := by
  rw [← ball_affineD hd (e^2-s^2) (1+a*s) b, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  have heq : s^2+‖y‖^2 ≤ e^2 ↔ ‖y‖^2 ≤ e^2-s^2 := by constructor <;> intro hx <;> linarith
  simp only [tiltedD, heq]
  split <;> simp

lemma clip_ballD (hd : 0 < d) {e : ℝ} (he : 0 < e) (a t s : ℝ) :
    (1+a*s)*unitBallD d * (max (e^2-s^2) 0)^d * max (t+a+s) 0 =
      unitBallD d * (Icc (lower e a t) e).indicator
        (fun u => (e^2-u^2)^d * (1+a*u) * (t+a+u)) s := by
  by_cases hs : s ∈ Icc (lower e a t) e
  · rw [indicator_of_mem hs]
    obtain ⟨hl,hu⟩ := hs
    by_cases h : s = e
    · subst s; simp [zero_pow hd.ne']
    have hlow : max (-e) (-(t+a)) ≤ s :=
      (min_le_iff.mp hl).resolve_left (not_le_of_gt (lt_of_le_of_ne hu h))
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlow
    have hpos : 0 ≤ e^2-s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ e+s by linarith)]
    rw [max_eq_left hpos, max_eq_left (show 0 ≤ t+a+s by linarith)]
    ring
  rw [indicator_of_notMem hs, mul_zero]
  rcases le_total (e^2-s^2) 0 with h|h
  · rw [max_eq_right h, zero_pow hd.ne']; ring
  have h' := abs_le.mp (bound2 s e he.le (by linarith))
  have hd' : t+a+s ≤ 0 := by
    by_contra! hpos
    exact hs ⟨min_le_of_right_le (max_le h'.1 (by linarith)), h'.2⟩
  rw [max_eq_right hd', mul_zero]

theorem weight_capD (hd : 0 < d) {e : ℝ} (he : 0 < e)
    (a : ℝ) (b : Transverse d) (t : ℝ) (hu : a^2+‖b‖^2=1) :
    (∫ w, weightD e a b t w) = unitBallD d * capD d e a t := by
  rw [weight_tiltD e a b t hu, Measure.volume_eq_prod ℝ (Transverse d),
      integral_prod (tiltedD e a b t) (tilted_integrableD he a b t)]
  simp_rw [ball_sliceD hd, clip_ballD hd he]
  rw [integral_const_mul, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, capD, intervalIntegral.integral_of_le]
  exact min_le_left _ _

#print axioms weight_capD
end Arnold1987
