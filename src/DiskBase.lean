import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Normed.Algebra.Basic

/-! The disk algebra, realized as a closed subalgebra of the continuous functions
on the compact closed unit disk, with its supremum norm. -/
noncomputable section
namespace ArnoldGerms.Disk
open Filter Topology Metric
open scoped Classical

abbrev K := ↥(Metric.closedBall (0 : ℂ) 1)

private def extend (F : C(K,ℂ)) (z : ℂ) : ℂ :=
  if hz : z ∈ closedBall (0 : ℂ) 1 then F ⟨z,hz⟩ else 0

private lemma extend_eq (F : C(K,ℂ)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    extend F z = F ⟨z,hz⟩ := dif_pos hz

def alg : Subalgebra ℂ C(K,ℂ) where
  carrier := {F | DifferentiableOn ℂ (extend F) (ball 0 1)}
  add_mem' := by
    intro F G hF hG
    apply DifferentiableOn.congr (DifferentiableOn.add hF hG)
    intro z hz
    simp only [extend_eq _ (ball_subset_closedBall hz), Pi.add_apply, ContinuousMap.add_apply]
  mul_mem' := by
    intro F G hF hG
    apply DifferentiableOn.congr (DifferentiableOn.mul hF hG)
    intro z hz
    simp only [extend_eq _ (ball_subset_closedBall hz), Pi.mul_apply, ContinuousMap.mul_apply]
  algebraMap_mem' := by
    intro c
    apply DifferentiableOn.congr (differentiableOn_const c)
    intro z hz
    rw [extend_eq _ (ball_subset_closedBall hz)]
    rfl

abbrev D := ↥alg

/-- Uniform convergence on the closed disk implies local uniform convergence
on its interior. In particular the holomorphic subalgebra is complete. -/
theorem alg_closed : IsClosed (alg : Set C(K,ℂ)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro F f hF hf
  have ht : TendstoUniformlyOn (fun n => extend (F n)) (extend f) atTop (ball 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with n hn z hz
    have hc := ball_subset_closedBall hz
    rw [extend_eq _ hc, extend_eq _ hc, dist_eq_norm]
    rw [dist_comm, dist_eq_norm] at hn
    exact lt_of_le_of_lt ((f-F n).norm_coe_le_norm ⟨z,hc⟩) hn
  exact ht.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n => hF n)) isOpen_ball

instance : CompleteSpace D := alg_closed.isComplete.completeSpace_coe

/-- Extend a function on the closed disk by zero. -/
def D.coe (F : D) : ℂ → ℂ := extend F.val

theorem coe_val (F : D) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    F.coe z = F.val ⟨z,hz⟩ := extend_eq _ hz

theorem coe_outside (F : D) {z : ℂ} (hz : 1 < ‖z‖) : F.coe z = 0 := by
  simp [D.coe,extend,mem_closedBall,not_le.mpr hz]

theorem diff (F : D) : DifferentiableOn ℂ F.coe (ball 0 1) := F.property

theorem analytic (F : D) {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ F.coe z :=
  (diff F).analyticOnNhd isOpen_ball _ (by simpa [mem_ball] using hz)

theorem continuousOn_coe (F : D) : ContinuousOn F.coe (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_restrict]
  have he : (closedBall (0:ℂ) 1).restrict F.coe = (F.val : K → ℂ) := by
    funext z
    exact coe_val F z.property
  rw [he]
  exact F.val.continuous

theorem norm_coe_le (F : D) (z : ℂ) : ‖F.coe z‖ ≤ ‖F‖ := by
  rcases le_or_gt ‖z‖ 1 with hz|hz
  · have hh : z ∈ closedBall (0 : ℂ) 1 := by simpa [mem_closedBall] using hz
    rw [coe_val F hh]
    exact F.val.norm_coe_le_norm _
  · rw [coe_outside F hz, norm_zero]
    exact norm_nonneg _

theorem norm_le_iff (F : D) {r : ℝ} (hr : 0 ≤ r) :
    ‖F‖ ≤ r ↔ ∀ z, ‖z‖ ≤ 1 → ‖F.coe z‖ ≤ r := by
  refine ⟨fun h z _ => (norm_coe_le F z).trans h,fun hh => ?_⟩
  apply (F.val.norm_le hr).mpr
  intro z
  have h := hh z.val (by simpa only [mem_closedBall,dist_zero_right] using z.property)
  rw [coe_val F z.property] at h
  exact h

theorem ext {F G : D} (h : ∀ z, ‖z‖ ≤ 1 → F.coe z = G.coe z) : F = G := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  have hz := h z.val (by simpa only [mem_closedBall,dist_zero_right] using z.property)
  rw [coe_val _ z.property,coe_val _ z.property] at hz
  exact hz

def mk (f : ℂ → ℂ) (hc : ContinuousOn f (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1)) :
    D := by
  let F : C(K,ℂ) := ⟨_,hc.restrict⟩
  refine ⟨F,hd.congr ?_⟩
  intro z hz
  exact extend_eq F (ball_subset_closedBall hz)

theorem coe_mk (f : ℂ → ℂ) (hc : ContinuousOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (mk f hc hd).coe z = f z := by
  rw [coe_val _ (show z ∈ closedBall (0:ℂ) 1 by simpa [mem_closedBall] using hz)]
  rfl

def Z : D := mk id continuousOn_id differentiableOn_id

theorem coe_Z {z : ℂ} (hz : ‖z‖ ≤ 1) : Z.coe z = z := coe_mk _ _ _ hz

theorem norm_Z : ‖Z‖ = 1 := by
  apply le_antisymm
  · exact (norm_le_iff Z one_pos.le).mpr fun z hz => by rwa [coe_Z hz]
  · simpa only [coe_Z (show ‖(1:ℂ)‖ ≤ 1 by simp),norm_one] using norm_coe_le Z 1

@[simp] theorem coe_zero (z : ℂ) : (0:D).coe z = 0 := by
  rcases le_or_gt ‖z‖ 1 with hz|hz
  · rw [coe_val _ (show z ∈ closedBall (0:ℂ) 1 by simpa [mem_closedBall] using hz)]
    rfl
  · exact coe_outside _ hz

theorem coe_one {z : ℂ} (hz : ‖z‖ ≤ 1) : (1:D).coe z = 1 := by
  rw [coe_val _ (show z ∈ closedBall (0:ℂ) 1 by simpa [mem_closedBall] using hz)]
  rfl

@[simp] theorem coe_add (F G : D) (z : ℂ) : (F+G).coe z = F.coe z + G.coe z := by
  rcases le_or_gt ‖z‖ 1 with hz|hz
  · simp only [coe_val _ (show z ∈ closedBall (0:ℂ) 1 by simpa [mem_closedBall] using hz)]
    rfl
  · simp only [coe_outside _ hz,add_zero]

@[simp] theorem coe_sub (F G : D) (z : ℂ) : (F-G).coe z = F.coe z - G.coe z := by
  rcases le_or_gt ‖z‖ 1 with hz|hz
  · simp only [coe_val _ (show z ∈ closedBall (0:ℂ) 1 by simpa [mem_closedBall] using hz)]
    rfl
  · simp only [coe_outside _ hz,sub_zero]

@[simp] theorem coe_mul (F G : D) (z : ℂ) : (F*G).coe z = F.coe z * G.coe z := by
  rcases le_or_gt ‖z‖ 1 with hz|hz
  · simp only [coe_val _ (show z ∈ closedBall (0:ℂ) 1 by simpa [mem_closedBall] using hz)]
    rfl
  · simp only [coe_outside _ hz,mul_zero]

@[simp] theorem coe_smul (c : ℂ) (F : D) (z : ℂ) : (c • F).coe z = c • F.coe z := by
  rcases le_or_gt ‖z‖ 1 with hz|hz
  · simp only [coe_val _ (show z ∈ closedBall (0:ℂ) 1 by simpa [mem_closedBall] using hz)]
    rfl
  · simp only [coe_outside _ hz,smul_zero]

theorem coe_pow (F : D) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : (F^n).coe z = F.coe z ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,coe_one hz]
  | succ n ih => rw [pow_succ,coe_mul,ih,pow_succ]

def eval (z : ℂ) : D →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    {toFun := fun F => F.coe z
     map_add' := fun F G => coe_add F G z
     map_smul' := fun c F => coe_smul c F z}
    1 (fun F => by simpa only [one_mul] using norm_coe_le F z)

@[simp] theorem eval_apply (z : ℂ) (F : D) : eval z F = F.coe z := rfl

theorem eval_norm_le (z : ℂ) : ‖eval z‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ one_pos.le
    (fun F => by simpa only [one_mul,eval_apply] using norm_coe_le F z)

instance : NormOneClass D where
  norm_one := by
    apply le_antisymm
    · exact (norm_le_iff 1 one_pos.le).mpr fun z hz => by rw [coe_one hz, norm_one]
    · simpa only [coe_one (show ‖(1:ℂ)‖ ≤ 1 by simp),norm_one] using norm_coe_le 1 1

#print axioms alg_closed
#print axioms norm_Z
#print axioms analytic
end ArnoldGerms.Disk
