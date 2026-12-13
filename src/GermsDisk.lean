import GermsExact
import DiskV

/-!
# The approximants in the disk algebra

Conjugating all maps by a single fixed dilation ensures the geometric
perturbation bound from the manuscript. Absolute summability also holds
before the dilation.
-/
noncomputable section
namespace ArnoldGerms.Approx
open PowerSeries Filter Topology
open Disk (D Z V)
set_option maxHeartbeats 850000

def Bounded (h : S) : Prop := ∀ n, J h n ≤ 2
variable {h g : S} {k : ℕ}

lemma coeff_sum (hh : Bounded h) : Summable (fun i => ‖coeff i h‖) :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) hh

lemma value_sum (hh : Bounded h) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun i : ℕ => z^i * coeff i h) ((series h).sum z) := by
  have hs : Summable (fun i : ℕ => z^i * coeff i h) := by
    apply (coeff_sum hh).of_norm_bounded
    intro i
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  simpa only [FormalMultilinearSeries.sum,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    series,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul] using hs.hasSum

lemma value_sub (hh : Bounded h) (hg : Bounded g) (hs : Same k h g)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(series h).sum z - (series g).sum z‖ ≤ ‖z‖^k * 4 := by
  have hJ (n : ℕ) : J (h-g) n ≤ 4 := by linarith [J_sub h g n,hh n,hg n]
  have hc : Summable (fun i => ‖coeff i (h-g)‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hJ
  apply le_trans _ (mul_le_mul_of_nonneg_left (hc.tsum_le_of_sum_range_le hJ) (by positivity))
  apply ((value_sum hh hz).sub (value_sum hg hz)).norm_le_of_bounded
    (hc.hasSum.mul_left (‖z‖^k))
  intro i
  simp only [← mul_sub,map_sub,norm_mul,norm_pow]
  rcases lt_or_ge i k with hi|hi
  · simp [hs i hi]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hz hi) (norm_nonneg _)

/-- z ↦ 32 h(z/32) on the closed unit disk. -/
def lift (h : S) : D :=
  (32:ℂ) • ∑' i : ℕ, coeff i h • ((32:ℂ)⁻¹ • Z)^i

lemma lift_apply (hh : Bounded h) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (lift h).coe z = 32 * (series h).sum ((32:ℂ)⁻¹ * z) := by
  have hs : Summable (fun i : ℕ => coeff i h • ((32:ℂ)⁻¹ • Z)^i) := by
    apply (coeff_sum hh).of_norm_bounded
    intro i
    rw [norm_smul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply le_trans (norm_pow_le _ _)
    apply pow_le_one₀ (norm_nonneg _)
    rw [norm_smul,Disk.norm_Z,norm_inv]
    norm_num
  rw [lift,Disk.coe_smul,← Disk.eval_apply,(Disk.eval z).map_tsum hs]
  simp only [Disk.eval_apply,Disk.coe_smul,Disk.coe_pow _ _ hz,Disk.coe_Z hz,
    FormalMultilinearSeries.sum,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    series,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul]
  congr 1
  apply tsum_congr
  intro i
  ring

lemma lift_X : lift X = Z := by
  apply Disk.ext
  intro z hz
  have hb : Bounded X := fun n => (J_X n).trans (by norm_num)
  rw [lift_apply hb hz,Disk.coe_Z hz]
  have he : ‖(32:ℂ)⁻¹ * z‖ ≤ 1 := by rw [norm_mul,norm_inv]; norm_num; linarith
  rw [← (value_sum hb he).tsum_eq,tsum_eq_single 1]
  · rw [coeff_one_X,pow_one,mul_one]
    ring
  · intro i hi
    rw [coeff_X,if_neg hi,mul_zero]

lemma lift_difference (hh : Bounded h) (hg : Bounded g) (hs : Same k h g)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(lift h - lift g).coe z‖ ≤ 128*(1/32:ℝ)^k * ‖z‖^k := by
  have he : ‖(32:ℂ)⁻¹ * z‖ ≤ 1 := by rw [norm_mul,norm_inv]; norm_num; linarith
  rw [Disk.coe_sub,lift_apply hh hz,lift_apply hg hz,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left (value_sub hh hg hs he) (norm_nonneg _)).trans ?_
  rw [norm_mul,norm_inv,mul_pow]
  norm_num
  exact le_of_eq (by ring)

lemma lift_V (hh : Bounded h) (hg : Bounded g) (hs : Same (k+1) h g) :
    lift h - lift g ∈ V k := by
  refine ⟨128*(1/32:ℝ)^(k+1),?_⟩
  intro z hz
  exact lift_difference hh hg hs (by simpa [Metric.mem_closedBall] using hz)

lemma lift_norm (hh : Bounded h) (hg : Bounded g) (hs : Same k h g) :
    ‖lift h - lift g‖ ≤ 128*(1/32:ℝ)^k := by
  apply (Disk.norm_le_iff _ (by positivity)).mpr
  intro z hz
  exact (lift_difference hh hg hs hz).trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) hz))

#print axioms lift_apply
#print axioms lift_V
#print axioms lift_norm
end ArnoldGerms.Approx
