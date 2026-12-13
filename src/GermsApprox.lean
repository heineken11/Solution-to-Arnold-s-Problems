import GermsDisk

/-!
# Exact disk-algebra stages and geometric convergence
The maps, fixed jets, rigorous perturbation bound and flow identities are
simultaneous. A common conjugation by z ↦ z/32 is built into the maps.
-/
noncomputable section
namespace ArnoldGerms.Approx
open PowerSeries Filter Topology Ordinary
open Disk (D Z V)
set_option maxHeartbeats 850000

lemma conjugacy {h : S} (hh : Bounded h) (hz : (series h).sum 0 = 0) (w : Word) :
    ∀ᶠ z in 𝓝 0, wordFun (letters (lift h).coe) w z =
      32 * wordFun (letters (series h).sum) w ((32:ℂ)⁻¹ * z) := by
  have ha : Anal (lift h).coe := Disk.analytic _ (by simp)
  have he : (lift h).coe 0 = 0 := by
    rw [lift_apply hh (by simp : ‖(0:ℂ)‖ ≤ 1),mul_zero,hz,mul_zero]
  induction w with
  | nil =>
    apply Eventually.of_forall
    intro z
    change z = 32 * ((32:ℂ)⁻¹ * z)
    ring
  | cons c w ih =>
    cases c
    · let u := wordFun (letters (lift h).coe) w
      have hw := bridge (good_generators ha he) w
      have hu : ContinuousAt (fun z => b⁻¹ * u z) 0 :=
        continuousAt_const.mul hw.1.continuousAt
      have hn : ∀ᶠ z in 𝓝 0, ‖b⁻¹ * u z‖ ≤ 1 := by
        have h0 : u 0 = 0 := hw.2.1
        exact (hu.norm.eventually_lt continuousAt_const (by simp [h0])).mono fun _ ht => ht.le
      filter_upwards [ih,hn] with z hi hb
      simp only [wordFun,Function.comp_apply,letters]
      rw [lift_apply hh hb]
      unfold u
      rw [hi]
      ring_nf
    · filter_upwards [ih] with z hi
      simp only [wordFun,Function.comp_apply,letters]
      rw [hi]
      ring

lemma flow_scale (d : ℕ) (t z : ℂ) :
    32 * Flow.P d t ((32:ℂ)⁻¹ * z) = Flow.P d (t * ((32:ℂ)⁻¹)^d) z := by
  have h : Flow.base d t (32⁻¹*z) = Flow.base d (t * ((32:ℂ)⁻¹)^d) z := by
    unfold Flow.base
    rw [mul_pow]
    ring
  rw [Flow.P,Flow.P,Flow.unitFactor,Flow.unitFactor,h,← mul_assoc,← mul_assoc]
  norm_num

lemma tangent_disk {h : S} (hh : Bounded h) (ht : Tang h) : lift h - Z ∈ V 1 := by
  rw [← lift_X]
  apply lift_V hh (fun n => (J_X n).trans (by norm_num))
  intro i hi
  have he : i = 0 ∨ i = 1 := by omega
  rcases he with rfl|rfl
  · rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_X]
    exact ht.1
  · rw [ht.2,coeff_one_X]

namespace Stages
open Controlled
variable (A : ℕ → ℝ)

def F (j : ℕ) : D := lift (exactSeries A j)
def finalMap : D := lift (Controlled.limit A)
def timeValue (j : ℕ) := time A j * ((32:ℂ)⁻¹)^(Controlled.seq A (j+1)).d

lemma agree_step (j : ℕ) :
    Same ((Controlled.seq A (j+1)).d+1) (exactSeries A (j+1)) (exactSeries A j) := by
  have hs := exact_spec A j
  have ht := exact_spec A (j+1)
  have hi := exact_earlier A (Nat.le_succ j)
  apply formal_injective hs.1 ht.1 (Controlled.seq A j).live (hi.chain hs.2.1.flip)
  rw [hs.2.2]
  exact ((run_same ht.1.1 (Controlled.seq A (j+1)).tg.1 ht.2.1 _).weaken
    (Nat.le_succ _)).chain (Controlled.step A j).high

lemma initial : F A 0 = Z := by
  have hf := (exact_spec A 0).1.1
  have he := (exact_spec A 0).2.2
  change run (exactSeries A 0) [false,true] = X at he
  rw [run_B hf,run_L hf,run_nil,inv_smul_smul₀ b0,comp_X_right] at he
  rw [F,he,lift_X]

lemma decay (j : ℕ) :
    128*(1/32:ℝ)^((Controlled.seq A j).d+2) < (1/2:ℝ)^(j+2) := by
  have hd : j ≤ (Controlled.seq A j).d := (Controlled.increase_d A).id_le j
  have h1 := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/32 by norm_num) (by norm_num) hd
  have h2 := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/32 by norm_num) (show (1:ℝ)/32 ≤ 1/2 by norm_num) j
  rw [pow_add,pow_add]
  nlinarith [show 0 < (1/2:ℝ)^j by positivity]

lemma geometric {j k : ℕ} (hj : j ≤ k) :
    ‖F A k - F A j‖ < (1/2:ℝ)^(j+2) := by
  have hs := (exact_earlier A hj).chain (exact_spec A j).2.1.flip
  exact (lift_norm (exact_bound A k) (exact_bound A j) hs).trans_lt (decay A j)

lemma converges : Tendsto (F A) atTop (𝓝 (finalMap A)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro j
  exact ((lift_norm (exact_bound A j) (limit_bound A) (exact_agree A j)).trans
    (decay A j).le).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show j ≤ j+2 by omega))

lemma near_zero : Tendsto (fun z : ℂ => 32⁻¹*z) (𝓝 0) (𝓝 0) := by
  simpa only [ContinuousAt,mul_zero] using
    (continuousAt_const (y := (32:ℂ)⁻¹)).mul (continuousAt_id' (y := (0:ℂ)))

lemma exact_word (j : ℕ) :
    ∀ᶠ z in 𝓝 0, W (F A j).coe (Controlled.seq A j).t z = z := by
  have hc := conjugacy (exact_bound A j) (H_spec A j).2.1 (word (Controlled.seq A j).t)
  filter_upwards [hc,near_zero.eventually (exact_identity A j)] with z hz hi
  rw [F,W,hz]
  change 32 * W (H A j) (Controlled.seq A j).t (32⁻¹ * z) = z
  rw [hi]
  ring

lemma preceding_word (j : ℕ) :
    ∀ᶠ z in 𝓝 0, W (F A (j+1)).coe (Controlled.seq A j).t z =
      Flow.P (Controlled.seq A (j+1)).d (timeValue A j) z := by
  have hc := conjugacy (exact_bound A (j+1)) (H_spec A (j+1)).2.1
    (word (Controlled.seq A j).t)
  filter_upwards [hc,near_zero.eventually (exact_time A j).2.2.2] with z hz hi
  rw [F,W,hz]
  change 32 * W (H A (j+1)) (Controlled.seq A j).t (32⁻¹ * z) = _
  rw [hi,flow_scale]
  rfl

theorem disk_construction :
    F A 0 = Z ∧ finalMap A - Z ∈ V 1 ∧ Tendsto (F A) atTop (𝓝 (finalMap A)) ∧
    ∀ j, F A j - Z ∈ V 1 ∧ (F A (j+1) - F A j) ∈ V (Controlled.seq A (j+1)).d ∧
      ‖F A (j+1) - F A j‖ < (1/2:ℝ)^(j+2) ∧
      Odd (Controlled.seq A (j+1)).d ∧ timeValue A j ≠ 0 ∧
      (∀ᶠ z in 𝓝 0, W (F A j).coe (Controlled.seq A j).t z = z) ∧
      (∀ᶠ z in 𝓝 0, W (F A (j+1)).coe (Controlled.seq A j).t z =
        Flow.P (Controlled.seq A (j+1)).d (timeValue A j) z) := by
  refine ⟨initial A,tangent_disk (limit_bound A) (Controlled.limit_tang A),converges A,fun j => ?_⟩
  exact ⟨tangent_disk (exact_bound A j) (exact_spec A j).1,
    lift_V (exact_bound A (j+1)) (exact_bound A j) (agree_step A j),geometric A (Nat.le_succ j),
    (exact_time A j).1,mul_ne_zero (exact_time A j).2.1 (pow_ne_zero _ (by norm_num)),
    exact_word A j, preceding_word A j⟩

#print axioms disk_construction
end Stages
end ArnoldGerms.Approx
