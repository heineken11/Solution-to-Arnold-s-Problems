import DiskCoeff
import DiskSeries

/-! Jointly analytic composition on the disk algebra. The outer argument
depends linearly on the function, through a power series of operators. -/
noncomputable section
namespace ArnoldGerms.Disk
open Filter Topology Metric

def comp (p : D × D) : D :=
  if ‖p.2‖ < 2 then (-2:ℂ) • (Series.operators coeff).sum ((-1/2:ℂ) • p.2) p.1 else 0

theorem comp_apply (p : D × D) (hp : ‖p.2‖ < 2) (z : ℂ)
    (hz : z ∈ Metric.closedBall (0:ℂ) 1) :
    (comp p).coe z = -2 * p.1.coe (-p.2.coe z / 2) := by
  let H := (-1/2:ℂ) • p.2
  have hn : ‖H‖ < 1 := by
    unfold H
    rw [norm_smul, show ‖(-1/2:ℂ)‖ = 1/2 by norm_num]
    linarith
  have h₁ := (Series.hasSum coeff coeff_norm hn p.1).mapL (eval z)
  have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
  have h₂ := coeff_hasSum p.1 ((norm_coe_le H z).trans_lt hn)
  have h : ((Series.operators coeff).sum H p.1).coe z = p.1.coe (H.coe z) := by
    refine h₁.unique (h₂.congr_fun ?_)
    intro n
    rw [eval_apply,coe_smul,coe_pow _ _ hz',smul_eq_mul]
  have hH : H.coe z = -p.2.coe z / 2 := by
    unfold H
    rw [coe_smul,smul_eq_mul]
    ring
  rw [comp, if_pos hp,coe_smul,smul_eq_mul,h,hH]

theorem comp_analytic (p : D × D) (hp : ‖p.2‖ < 2) : AnalyticAt ℂ comp p := by
  apply (Series.apply_analytic coeff coeff_norm hp).congr
  have hh : ∀ᶠ q : D × D in 𝓝 p, ‖q.2‖ < 2 :=
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hp
  filter_upwards [hh] with q hq
  rw [comp,if_pos hq]

theorem comp_Z_left (H : D) (hh : ‖H‖ < 2) : comp (Z,H) = H := by
  apply ext
  intro z hz
  have hz' : ‖-H.coe z / 2‖ ≤ 1 := by
    rw [norm_div,norm_neg,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith [norm_coe_le H z]
  rw [comp_apply (Z,H) hh z (by simpa [mem_closedBall] using hz)]
  change -2 * Z.coe (-H.coe z / 2) = H.coe z
  rw [coe_Z hz']
  ring

theorem comp_Z : comp (Z,Z) = Z := comp_Z_left Z (by rw [norm_Z]; norm_num)

private def scaleOp {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (T : A →L[ℂ] A) : A →L[ℂ] A := (-2:ℂ) • T

/-- Linear operator acting on perturbations of the outer function. -/
def compLinear : D →L[ℂ] D := scaleOp ((Series.operators coeff).sum ((-1/2:ℂ) • Z))

theorem compLinear_apply (G : D) : compLinear G = comp (G,Z) := by
  rw [comp,if_pos (show ‖(G,Z).2‖ < 2 by change ‖Z‖ < 2; rw [norm_Z]; norm_num)]
  rfl

theorem comp_deriv (p : D × D) :
    fderiv ℂ comp (Z,Z) p = p.2 + comp (p.1,Z) := by
  have hn : ‖Z‖ < 2 := by rw [norm_Z]; norm_num
  have hd := (comp_analytic (Z,Z) hn).differentiableAt.hasFDerivAt
  have hl : HasFDerivAt (fun G => comp (G,Z)) compLinear Z :=
    compLinear.hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun G => (compLinear_apply G).symm)
  have hr : HasFDerivAt (fun H => comp (Z,H)) (ContinuousLinearMap.id ℂ D) Z := by
    apply (hasFDerivAt_id Z).congr_of_eventuallyEq
    have hh : ∀ᶠ H : D in 𝓝 Z, ‖H‖ < 2 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const hn
    filter_upwards [hh] with H hH
    exact comp_Z_left H hH
  have hl' := (hd.comp (f := fun G => (G,Z)) Z (hasFDerivAt_prodMk_left Z Z)).unique hl
  have hr' := (hd.comp (f := fun H => (Z,H)) Z (hasFDerivAt_prodMk_right Z Z)).unique hr
  have hsum : p = ContinuousLinearMap.inr ℂ D D p.2 + ContinuousLinearMap.inl ℂ D D p.1 := by
    simp
  calc
    _ = fderiv ℂ comp (Z,Z)
        (ContinuousLinearMap.inr ℂ D D p.2 + ContinuousLinearMap.inl ℂ D D p.1) :=
      congrArg _ hsum
    _ = _ := by
      rw [map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        hr',hl',ContinuousLinearMap.id_apply,compLinear_apply]

#print axioms comp_apply
#print axioms comp_analytic
#print axioms comp_deriv
end ArnoldGerms.Disk
