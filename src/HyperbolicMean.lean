import HyperbolicExistence

/-! Continuity, strict monotonicity and the exact range of the mean of
the exponential inverse-phase speed. -/
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace ArnoldHyper.ExpModel

def W (D c x : ℝ) : ℝ := (1 + (D-1)*Real.exp (c*x))⁻¹
def w (D c s : ℝ) : ℝ := W D c (sin s ^ 2)
def avg (f : ℝ → ℝ) := (∫ x in (0:ℝ)..π, f x) / π
def mean (D c : ℝ) := avg (w D c)

variable {D : ℝ} (hd : 1 < D)
include hd

lemma denom_pos (c x : ℝ) : 0 < 1+(D-1)*Real.exp (c*x) := by
  have hh : 0 < D-1 := by linarith
  positivity

lemma W_analytic (c x : ℝ) : AnalyticAt ℝ (W D c) x := by
  have hp : AnalyticAt ℝ (fun y : ℝ => 1 + (D-1)*Real.exp (c*y)) x :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).rexp')
  exact hp.inv (denom_pos hd c x).ne'

lemma W_smooth (c : ℝ) : ContDiff ℝ ∞ (W D c) :=
  contDiff_iff_contDiffAt.mpr fun x => (W_analytic hd c x).contDiffAt

lemma w_smooth (c : ℝ) : ContDiff ℝ ∞ (w D c) :=
  (W_smooth hd c).comp (show ContDiff ℝ ∞ (fun s : ℝ => sin s ^ 2) by fun_prop)

lemma w_bound (c s : ℝ) : 0 < w D c s ∧ w D c s < 1 := by
  have hh := mul_pos (sub_pos.mpr hd) (Real.exp_pos (c * sin s ^ 2))
  exact ⟨inv_pos.mpr (denom_pos hd c _), inv_lt_one_of_one_lt₀ (by linarith)⟩

omit hd in
lemma w_per (D c : ℝ) : Periodic (w D c) π := by
  intro s
  rw [w,w,sin_add_pi,neg_sq]

private lemma mean_tendsto {l : Filter ℝ} [l.IsCountablyGenerated] (f : ℝ → ℝ)
    (hf : ∀ s, sin s ≠ 0 → Tendsto (fun c => w D c s) l (𝓝 (f s))) :
    Tendsto (mean D) l (𝓝 (avg f)) := by
  have hn : ∀ᵐ s : ℝ, Real.sin s ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ ((countable_range (fun n : ℤ => (n : ℝ)*π)).measure_zero volume)
    intro s hs
    exact Real.sin_eq_zero_iff.mp (not_not.mp hs)
  have he : ∀ᵐ s : ℝ, s ∈ uIoc (0:ℝ) π →
      Tendsto (fun c : ℝ => w D c s) l (𝓝 (f s)) := by
    filter_upwards [hn] with s hs
    exact fun _ => hf s hs
  have hi := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := w D) (f := f) (μ := volume) (a := 0) (b := π)
    (fun _ => (1:ℝ))
    (Eventually.of_forall (fun n => (w_smooth hd n).continuous.aestronglyMeasurable))
    (Eventually.of_forall (fun n => Eventually.of_forall (fun s _ => by
      rw [Real.norm_eq_abs, abs_of_pos (w_bound hd n s).1]
      exact (w_bound hd n s).2.le)))
    (continuous_const.intervalIntegrable _ _) he
  exact hi.div_const π

theorem mean_continuous : Continuous (mean D) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  apply mean_tendsto hd (w D c)
  intro s _
  exact (show ContinuousAt (fun t : ℝ => 1+(D-1)*Real.exp (t*sin s ^ 2)) c by fun_prop).inv₀
    (denom_pos hd c _).ne'

theorem mean_strictAnti : StrictAnti (mean D) := by
  intro a b hab
  unfold mean avg
  apply div_lt_div_of_pos_right _ pi_pos
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    pi_pos (w_smooth hd b).continuous.continuousOn (w_smooth hd a).continuous.continuousOn
  · intro s _
    apply (inv_le_inv₀ (denom_pos hd b _) (denom_pos hd a _)).mpr
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab.le (sq_nonneg _)))
      (sub_pos.mpr hd).le) 1
  · refine ⟨π/2, by constructor <;> linarith [pi_pos],?_⟩
    simp only [w,W,sin_pi_div_two,one_pow]
    exact (inv_lt_inv₀ (denom_pos hd b 1) (denom_pos hd a 1)).mpr
      (add_lt_add_left (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by simpa using hab : a*1 < b*1)) (sub_pos.mpr hd)) 1)

theorem mean_atTop : Tendsto (mean D) atTop (𝓝 0) := by
  have he : avg (fun _ => (0:ℝ)) = 0 := by simp [avg]
  rw [← he]
  apply mean_tendsto hd
  intro s hs
  have hl := Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_mul_const (sq_pos_of_ne_zero hs))
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ 1 (hl.const_mul_atTop (sub_pos.mpr hd)))

theorem mean_atBot : Tendsto (mean D) atBot (𝓝 1) := by
  have he : avg (fun _ => (1:ℝ)) = 1 := by simp [avg,pi_ne_zero]
  rw [← he]
  apply mean_tendsto hd
  intro s hs
  have hl := Real.tendsto_exp_atBot.comp
    (tendsto_id.atBot_mul_const (sq_pos_of_ne_zero hs))
  have hh : Tendsto (fun c : ℝ => 1+(D-1)*Real.exp (c*sin s ^ 2)) atBot (𝓝 1) := by
    simpa only [mul_zero,add_zero,id_eq,comp_def] using
      (tendsto_const_nhds (x := (1:ℝ))).add (hl.const_mul (D-1))
  simpa only [inv_one] using hh.inv₀ one_ne_zero

theorem mean_range : range (mean D) = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨c,rfl⟩
    have hh := mean_strictAnti hd
    have h₁ : 0 ≤ mean D (c+1) :=
      le_of_tendsto (mean_atTop hd) (eventually_ge_atTop (c+1) |>.mono fun _ h => hh.antitone h)
    have h₂ : mean D (c-1) ≤ 1 :=
      ge_of_tendsto (mean_atBot hd) (eventually_le_atBot (c-1) |>.mono fun _ h => hh.antitone h)
    exact ⟨h₁.trans_lt (hh (by linarith)),(hh (by linarith)).trans_le h₂⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨a,ha⟩ := ((mean_atBot hd).eventually_const_lt h₂).exists
    obtain ⟨b,hb,hab⟩ := (((mean_atTop hd).eventually_lt_const h₁).and (eventually_ge_atTop a)).exists
    obtain ⟨c,_,hc⟩ := intermediate_value_Icc' hab (mean_continuous hd).continuousOn
      (show y ∈ Icc (mean D b) (mean D a) from ⟨hb.le,ha.le⟩)
    exact ⟨c,hc⟩

theorem choose_coeff {r : ℝ} (hr : 2 ≤ r) : ∃! c, mean D c = 1/r := by
  have hh : 1/r ∈ range (mean D) := by
    rw [mean_range hd]
    exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith : 0 < r)).mpr (by linarith)⟩
  obtain ⟨c,hc⟩ := hh
  exact ⟨c,hc,fun _ h => (mean_strictAnti hd).injective (h.trans hc.symm)⟩

#print axioms mean_continuous
#print axioms mean_strictAnti
#print axioms mean_range
#print axioms choose_coeff
end ArnoldHyper.ExpModel
