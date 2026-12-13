import DiskBase
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace ArnoldGerms.Disk
open Metric Set Filter
open scoped Topology

/-- A higher order Schwarz estimate. Extend the bounded quotient across
zero and apply the maximum modulus principle on the closed unit disk. -/
private lemma high_schwarz {f : ℂ → ℂ} {n : ℕ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) {C M : ℝ}
    (ho : ∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ C * ‖z‖^n)
    (hb : ∀ z, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) :
    ‖f z‖ ≤ M * ‖z‖^n := by
  by_cases hn : n = 0
  · simpa [hn] using hb z
  by_cases hz0 : z = 0
  · subst z
    simpa [zero_pow hn] using ho 0 hz
  let g : ℂ → ℂ := fun w => f w / w^n
  have hd : DifferentiableOn ℂ g (ball (0:ℂ) 1 \ {0}) :=
    (hf.mono diff_subset).div (differentiableOn_id.pow n)
      (fun _ hw => pow_ne_zero _ hw.2)
  have hu : BddAbove ((norm ∘ g) '' (ball (0:ℂ) 1 \ {0})) := by
    refine ⟨C,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    change ‖f w / w^n‖ ≤ C
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hw.2) _)]
    exact ho w (ball_subset_closedBall hw.1)
  let G := Function.update g 0 (limUnder (𝓝[≠] (0:ℂ)) g)
  have he {w : ℂ} (hw : w ≠ 0) : G w = f w / w^n := Function.update_of_ne hw _ _
  have hd' : DifferentiableOn ℂ G (ball 0 1) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ zero_lt_one) hd hu
  have hG : DiffContOnCl ℂ G (ball 0 1) := by
    refine ⟨hd', ?_⟩
    rw [closure_ball _ one_ne_zero]
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      exact (hd'.continuousOn.continuousAt (ball_mem_nhds _ zero_lt_one)).continuousWithinAt
    have hc' : ContinuousWithinAt g (closedBall 0 1) w :=
      (hc w hw).div (continuousWithinAt_id.pow n) (pow_ne_zero _ hw0)
    apply hc'.congr_of_eventuallyEq_of_mem _ hw
    filter_upwards [(continuousAt_id.eventually_ne hw0).filter_mono nhdsWithin_le_nhds] with x hx
    exact he hx
  have hb' (w : ℂ) (hw : w ∈ frontier (ball (0:ℂ) 1)) : ‖G w‖ ≤ M := by
    rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := by intro h; simp [h] at hw
    rw [he hw0,norm_div,norm_pow,hw,one_pow,div_one]
    exact hb _
  have H := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG hb'
    (show z ∈ closure (ball (0:ℂ) 1) by rwa [closure_ball _ one_ne_zero])
  rwa [he hz0, norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz0) _)] at H

/-- Closed subspace of disk algebra functions vanishing to order at least r+1. -/
def V (r : ℕ) : Submodule ℂ D where
  carrier := {F | ∃ C : ℝ, ∀ z ∈ closedBall (0:ℂ) 1, ‖eval z F‖ ≤ C * ‖z‖^(r+1)}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro F G ⟨C,hC⟩ ⟨D',hD⟩
    refine ⟨C+D',fun z hz => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC z hz) (hD z hz))
  smul_mem' := by
    rintro c F ⟨C,hC⟩
    refine ⟨‖c‖*C,fun z hz => ?_⟩
    rw [map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)

theorem norm_eval_le {r : ℕ} {F : D} (h : F ∈ V r) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) :
    ‖eval z F‖ ≤ ‖F‖ * ‖z‖^(r+1) := by
  obtain ⟨C,hC⟩ := h
  rw [eval_apply]
  exact high_schwarz (diff F) (continuousOn_coe F) (C := C)
    (fun w hw => by rw [← eval_apply]; exact hC w hw) (norm_coe_le F) hz

theorem V_mono {r s : ℕ} (hrs : r ≤ s) : V s ≤ V r := by
  intro F hF
  refine ⟨‖F‖,fun z hz => (norm_eval_le hF hz).trans ?_⟩
  rw [mem_closedBall, dist_zero_right] at hz
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) hz (Nat.succ_le_succ hrs)) (norm_nonneg _)

theorem V_closed (r : ℕ) : IsClosed (V r : Set D) := by
  have he : (V r : Set D) =
      ⋂ z : ℂ, ⋂ _ : z ∈ closedBall (0:ℂ) 1, {F : D | ‖eval z F‖ ≤ ‖F‖*‖z‖^(r+1)} := by
    ext F
    simp only [mem_iInter, mem_setOf_eq]
    exact ⟨fun h _ hz => norm_eval_le h hz,fun h => ⟨‖F‖,h⟩⟩
  rw [he]
  exact isClosed_iInter (fun z => isClosed_iInter (fun _ =>
    isClosed_le (eval z).continuous.norm (continuous_norm.mul continuous_const)))

instance (r : ℕ) : CompleteSpace (V r) := by
  letI : IsClosed (V r : Set D) := V_closed r
  exact IsClosed.completeSpace_coe (s := (V r : Set D))

/-- The submodule condition only depends on the germ at the origin. -/
theorem mem_V_iff {F : D} {r : ℕ} :
    F ∈ V r ↔ F.coe =O[𝓝 (0:ℂ)] (fun z => z^(r+1)) := by
  rw [Asymptotics.isBigO_iff]
  constructor
  · intro h
    refine ⟨‖F‖,?_⟩
    filter_upwards [closedBall_mem_nhds (0:ℂ) zero_lt_one] with z hz
    rw [norm_pow,← eval_apply]
    exact norm_eval_le h hz
  · rintro ⟨C,hC⟩
    obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hC
    refine ⟨max C (‖F‖ / δ^(r+1)), fun z _ => ?_⟩
    rw [eval_apply]
    rcases lt_or_ge ‖z‖ δ with hz|hz
    · have h' := h (y := z) (by rwa [dist_zero_right])
      rw [norm_pow] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (norm_coe_le F z).trans (calc
        ‖F‖ = (‖F‖ / δ^(r+1)) * δ^(r+1) := by rw [div_mul_cancel₀ _ (by positivity)]
        _ ≤ _ := mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hδ.le hz _) (by positivity)
          ((show 0 ≤ ‖F‖ / δ^(r+1) by positivity).trans (le_max_right _ _)))

/-- Conjugation by z ↦ -2z contracts these subspaces at an explicit rate. -/
theorem contraction {r : ℕ} {F G : D} (h : F ∈ V r)
    (hg : ∀ z : ℂ, ‖z‖ ≤ 1 → G.coe z = -2 * F.coe (-z/2)) :
    ‖G‖ ≤ (2:ℝ)⁻¹ ^ r * ‖F‖ := by
  apply (norm_le_iff G (by positivity)).mpr
  intro z hz
  have hh : ‖-z / (2:ℂ)‖ ≤ (2:ℝ)⁻¹ := by
    rw [norm_div,norm_neg]
    norm_num
    linarith
  have hm : -z/2 ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact hh.trans (by norm_num)
  rw [hg z hz,norm_mul,← eval_apply]
  have h2 : ‖(-2:ℂ)‖ = 2 := by norm_num
  rw [h2]
  calc
    _ ≤ 2 * (‖F‖ * ((2:ℝ)⁻¹ ^ (r+1))) :=
      mul_le_mul_of_nonneg_left ((norm_eval_le h hm).trans <|
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh _) (norm_nonneg _))
        (by norm_num)
    _ = _ := by rw [pow_succ]; ring

#print axioms norm_eval_le
#print axioms V_closed
#print axioms mem_V_iff
#print axioms contraction

end ArnoldGerms.Disk
