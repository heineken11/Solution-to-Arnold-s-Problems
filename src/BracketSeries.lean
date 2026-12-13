import BracketBase

/-! A sparse analytic function and all of its tails. -/
noncomputable section
namespace ArnoldBracket
open Filter Topology Metric

def series (p : ℕ → ℕ) (z : ℂ) : ℂ := ∑' n : ℕ, z^(p n)

lemma series_bound {p : ℕ → ℕ} (h : ∀ n : ℕ, n ≤ p n) (n : ℕ)
    (z : ℂ) (hz : z ∈ ball (0:ℂ) (1/2)) :
    ‖z^(p n)‖ ≤ (1/2:ℝ)^n := by
  rw [mem_ball,dist_zero_right] at hz
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hz.le _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (h n))

lemma series_analytic {p : ℕ → ℕ} (h : ∀ n : ℕ, n ≤ p n) :
    AnalyticAt ℂ (series p) 0 := by
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n (z:ℂ) => z^(p n)) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun n => (differentiable_id.pow _).differentiableOn) isOpen_ball (series_bound h)
  exact hd.analyticAt (ball_mem_nhds _ (by norm_num))

lemma series_summable {p : ℕ → ℕ} (h : ∀ n : ℕ, n ≤ p n)
    (z : ℂ) (hz : z ∈ ball (0:ℂ) (1/2)) : Summable (fun n => z^(p n)) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun n => series_bound h n z hz)

def sparse (m : ℕ → ℕ) (i : ℕ) : FieldFn := series fun n => m (i+n)+1

lemma step_le {m : ℕ → ℕ} (hm : StrictMono m) (i n : ℕ) :
    m i + n ≤ m (i+n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h := hm (Nat.lt_succ_self (i+k))
    exact (Nat.succ_le_succ ih).trans h

lemma sparse_tails {m : ℕ → ℕ} (hm : StrictMono m) : Tails m 0 0 (sparse m) := by
  constructor
  · intro i _
    let p : ℕ → ℕ := fun n => m (i+n)-m i
    have hp : ∀ n, n ≤ p n := fun n => by unfold p; have := step_le hm i n; omega
    refine ⟨series p, series_analytic hp, ?_⟩
    filter_upwards with z
    unfold sparse series
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [← pow_add]
    congr 1
    unfold p
    have := step_le hm i n
    dsimp; omega
  · intro i _
    refine ⟨1,one_ne_zero,?_⟩
    filter_upwards [ball_mem_nhds (0:ℂ) (show (0:ℝ)<1/2 by norm_num)] with z hz
    have h := series_summable (p := fun n => m (i+n)+1)
      (fun n => by dsimp; have := step_le hm i n; omega) z hz
    rw [Pi.add_apply, mono, one_mul]
    unfold sparse series
    rw [h.tsum_eq_zero_add]
    simp only [Nat.add_zero]
    congr 1
    apply tsum_congr
    intro n
    rw [show i+(n+1)=i+1+n by omega]

#print axioms sparse_tails
end ArnoldBracket
