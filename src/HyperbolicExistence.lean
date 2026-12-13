import Hyperbolic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Every allowed winding occurs for homogeneous degree D > 1

Use a rational profile for the inverse phase derivative instead of inverting
the mean of an exponential profile. The log-radius then has an explicit primitive.
This even gives phase data with periodic part of period 2π independently of m.
-/
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
namespace Model

def Q (n : ℕ) (s : ℝ) : ℝ := 1 + (n : ℝ) * Real.sin s ^ 2
def K (n : ℕ) (s : ℝ) : ℝ := (Q n s)⁻¹
def J (n : ℕ) : ℝ := ∫ s in (0:ℝ)..2*π, K n s

theorem q_ge (n : ℕ) (s : ℝ) : 1 ≤ Q n s :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem q_pos (n : ℕ) (s : ℝ) : 0 < Q n s := zero_lt_one.trans_le (q_ge n s)

theorem q_sm (n : ℕ) : ContDiff ℝ ∞ (Q n) := by
  unfold Q
  fun_prop

theorem q_per (n : ℕ) : Periodic (Q n) (2*π) := by
  intro s
  rw [Q,Q, Real.sin_add_two_pi]

theorem k_sm (n : ℕ) : ContDiff ℝ ∞ (K n) :=
  (q_sm n).inv (fun x => (q_pos n x).ne')

theorem k_mem (n : ℕ) (s : ℝ) : K n s ∈ Icc (0:ℝ) 1 :=
  ⟨(inv_pos.mpr (q_pos n s)).le, inv_le_one_of_one_le₀ (q_ge n s)⟩

theorem j_nonneg (n : ℕ) : 0 ≤ J n :=
  intervalIntegral.integral_nonneg (by positivity) (fun s _ => (k_mem n s).1)

theorem j_zero : Tendsto J atTop (𝓝 0) := by
  have hn : ∀ᵐ s : ℝ, Real.sin s ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ ((countable_range (fun n : ℤ => (n : ℝ)*π)).measure_zero volume)
    intro s hs
    exact Real.sin_eq_zero_iff.mp (not_not.mp hs)
  have he : ∀ᵐ s : ℝ, s ∈ uIoc (0:ℝ) (2*π) →
      Tendsto (fun n : ℕ => K n s) atTop (𝓝 0) := by
    filter_upwards [hn] with s hs
    intro _
    have hl := tendsto_atTop_add_const_left atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero hs))
    exact tendsto_inv_atTop_zero.comp hl
  have hi := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := K) (f := fun _ => (0:ℝ)) (μ := volume) (a := 0) (b := 2*π)
    (fun _ => (1:ℝ))
    (Eventually.of_forall (fun n => (k_sm n).continuous.aestronglyMeasurable))
    (Eventually.of_forall (fun n => Eventually.of_forall (fun s _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (k_mem n s).1]
      exact (k_mem n s).2)))
    (continuous_const.intervalIntegrable _ _) he
  rw [intervalIntegral.integral_zero] at hi
  exact hi

/-- Choose a line segment between two slopes in (0,1), one fixed to be 1 / D.
The profile K has small enough integral to hit any required mean 1 / m. -/
theorem choose_coeff {D r : ℝ} (hd : 1 < D) (hr : 2 ≤ r) :
    ∃ (n : ℕ) (a : ℝ), 0 < a ∧ a < 1 ∧ a*(2*π) + (1/D-a)*J n = 2*π/r := by
  have hr0 : 0 < r := by linarith
  have hd0 : 0 < D := by linarith
  have hmu : 0 < 2*π/r := by positivity
  have hm : 2*π/r ≤ π := (div_le_iff₀ hr0).mpr (by nlinarith [Real.pi_pos])
  obtain ⟨n,hn⟩ := (j_zero.eventually_lt_const hmu).exists
  have hj := j_nonneg n
  have hp : 0 < 2*π - J n := by linarith
  have hl : J n / D ≤ J n := (div_le_iff₀ hd0).mpr (by nlinarith)
  have hu : 0 ≤ J n / D := div_nonneg hj hd0.le
  let a := (2*π/r - J n / D) / (2*π-J n)
  have ha : 0 < a := div_pos (by linarith) hp
  have hb : a < 1 := (div_lt_one hp).mpr (by linarith)
  refine ⟨n,a,ha,hb,?_⟩
  have he : a*(2*π-J n) = 2*π/r - J n / D := div_mul_cancel₀ _ hp.ne'
  rw [show J n/D = (1/D)*J n by ring] at he
  linarith

def w (D a : ℝ) (n : ℕ) (s : ℝ) : ℝ := a + (1/D-a)*K n s
def u (D a : ℝ) (n : ℕ) (s : ℝ) : ℝ := ∫ x in (0:ℝ)..s, w D a n x
def l (D a : ℝ) (n : ℕ) (s : ℝ) : ℝ := (D*a-1)/2 * Real.log (Q n s)

theorem w_sm (D a : ℝ) (n : ℕ) : ContDiff ℝ ∞ (w D a n) :=
  contDiff_const.add (contDiff_const.mul (k_sm n))

theorem w_per (D a : ℝ) (n : ℕ) : Periodic (w D a n) (2*π) := by
  intro s
  simp only [w,K,q_per n s]

theorem w_bound {D a : ℝ} (hd : 1 < D) (ha : 0 < a) (hb : a < 1)
    (n : ℕ) (s : ℝ) : 0 < w D a n s ∧ w D a n s < 1 := by
  have hd0 : 0 < D := by linarith
  have h1 := blend_pos (k_mem n s) ha (one_div_pos.mpr hd0)
  have h2 := blend_pos (k_mem n s) (sub_pos.mpr hb) (sub_pos.mpr ((div_lt_one hd0).mpr hd))
  unfold w
  constructor <;> linarith

theorem du (D a : ℝ) (n : ℕ) (s : ℝ) : HasDerivAt (u D a n) (w D a n s) s := by
  have hc := (w_sm D a n).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem u_sm (D a : ℝ) (n : ℕ) : ContDiff ℝ ∞ (u D a n) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun s => (du D a n s).differentiableAt,?_⟩
  rw [show deriv (u D a n) = w D a n from funext (fun s => (du D a n s).deriv)]
  exact w_sm D a n

theorem u_step (D a : ℝ) (n : ℕ) (s : ℝ) :
    u D a n (s+2*π) = u D a n s + (a*(2*π)+(1/D-a)*J n) := by
  have hd (x : ℝ) : HasDerivAt (fun y => u D a n (y+2*π) - u D a n y) 0 x := by
    have hh := ((du D a n (x+2*π)).comp_add_const x (2*π)).fun_sub (du D a n x)
    rw [w_per D a n x, sub_self] at hh
    exact hh
  have hv := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) s 0
  rw [zero_add, show u D a n 0 = 0 by simp [u], sub_zero] at hv
  have he : u D a n (2*π) = a*(2*π)+(1/D-a)*J n := by
    unfold u w J
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        ((continuous_const.mul (k_sm n).continuous).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  exact sub_eq_iff_eq_add'.mp (hv.trans he)

theorem l_sm (D a : ℝ) (n : ℕ) : ContDiff ℝ ∞ (l D a n) :=
  contDiff_const.mul ((q_sm n).log (fun s => (q_pos n s).ne'))

theorem l_per (D a : ℝ) (n : ℕ) : Periodic (l D a n) (2*π) := by
  intro s
  simp only [l,q_per n s]

theorem phase_eq {D : ℝ} (hd : 1 < D) (a : ℝ) (n : ℕ) (s : ℝ) :
    Real.sin s * deriv (l D a n) s = (D * deriv (u D a n) s - 1) * Real.cos s := by
  have hD : D ≠ 0 := by linarith
  have hq : HasDerivAt (Q n) (n * (2 * Real.sin s * Real.cos s)) s := by
    simpa only [Q, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (((Real.hasDerivAt_sin s).fun_pow 2).const_mul (n:ℝ)).const_add 1
  have hl := ((hq.log (q_pos n s).ne').const_mul ((D*a-1)/2)).deriv
  unfold l
  rw [hl, (du D a n s).deriv]
  unfold w K
  have hn := (q_pos n s).ne'
  field_simp
  unfold Q
  ring

end Model

theorem existence_model (D : ℝ) (hD : 1 < D) (m : ℤ) (hm : 2 ≤ m) :
    ∃ (a : ℝ) (n : ℕ), Data D (m*(2*Real.pi)) (Model.u D a n) (Model.l D a n) ∧
      (∀ s, Model.u D a n (s+2*π) = Model.u D a n s + 2*π/m) ∧
      Periodic (Model.l D a n) (2*π) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨n,a,ha,hb,hc⟩ := Model.choose_coeff hD hm'
  have hu (s : ℝ) : Model.u D a n (s+2*π) = Model.u D a n s + 2*π/m :=
    (Model.u_step D a n s).trans (congrArg (Model.u D a n s + ·) hc)
  have he : Periodic (fun s => Model.u D a n s - s/m) (2*π) := by
    intro s
    dsimp only
    rw [hu]
    ring
  have hl := Model.l_per D a n
  refine ⟨a,n,⟨Model.u_sm D a n,Model.l_sm D a n,
    ?_,?_,?_,?_,Model.phase_eq hD a n⟩,hu,hl⟩
  · intro s
    have hh := he.zsmul m s
    rw [zsmul_eq_mul, add_div, mul_div_cancel_left₀ _ (show (m : ℝ) ≠ 0 by linarith)] at hh
    linarith
  · simpa only [zsmul_eq_mul] using hl.zsmul m
  · intro s
    rw [(Model.du D a n s).deriv]
    exact (Model.w_bound hD ha hb n s).1
  · intro s
    rw [(Model.du D a n s).deriv]
    exact (Model.w_bound hD ha hb n s).2

theorem existence_periodic (D : ℝ) (hD : 1 < D) (m : ℤ) (hm : 2 ≤ m) :
    ∃ u l, Data D (m*(2*Real.pi)) u l ∧
      (∀ s, u (s+2*π) = u s + 2*π/m) ∧ Periodic l (2*π) := by
  obtain ⟨a,n,h⟩ := existence_model D hD m hm
  exact ⟨_,_,h⟩

theorem existence_data (D : ℝ) (hD : 1 < D) (m : ℤ) (hm : 2 ≤ m) :
    ∃ u l, Data D (m*(2*Real.pi)) u l := by
  obtain ⟨u,l,h,_,_⟩ := existence_periodic D hD m hm
  exact ⟨u,l,h⟩

#print axioms existence_periodic
#print axioms existence_data
end ArnoldHyper
