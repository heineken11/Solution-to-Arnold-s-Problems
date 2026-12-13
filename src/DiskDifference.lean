import DiskIteration
import Mathlib.Tactic.Ring

/-! Composition respects the order of vanishing of differences. The outer
difference is estimated at the common argument, and strict differentiability
controls the contribution from changing the argument. -/
noncomputable section
namespace ArnoldGerms.Disk
open Filter Topology Asymptotics
variable {G F H K' : ℂ → ℂ} {r : ℕ}

theorem conjugate_difference (hF : AnalyticAt ℂ F 0)
    (hH : AnalyticAt ℂ H 0) (hK : AnalyticAt ℂ K' 0)
    (hh : H 0 = 0) (hk : K' 0 = 0)
    (hgf : (fun z => G z - F z) =O[𝓝 (0:ℂ)] (fun z => z^(r+1)))
    (hhk : (fun z => H z - K' z) =O[𝓝 (0:ℂ)] (fun z => z^(r+1))) :
    (fun z => -2 * G (-H z / 2) - -2 * F (-K' z / 2)) =O[𝓝 (0:ℂ)]
      (fun z => z^(r+1)) := by
  let c : ℂ := -1/2
  have ht : Tendsto (fun z => c * H z) (𝓝 0) (𝓝 0) := by
    simpa only [hh,mul_zero] using hH.continuousAt.tendsto.const_mul c
  have hu : Tendsto (fun z => c * K' z) (𝓝 0) (𝓝 0) := by
    simpa only [hk,mul_zero] using hK.continuousAt.tendsto.const_mul c
  have hv : H =O[𝓝 (0:ℂ)] (fun z => z) := by
    simpa only [hh,sub_zero] using hH.differentiableAt.isBigO_sub
  have h₁ : (fun z => G (c*H z) - F (c*H z)) =O[𝓝 (0:ℂ)] (fun z => z^(r+1)) :=
    (hgf.comp_tendsto ht).trans ((hv.const_mul_left c).pow (r+1))
  have hd : (fun z => c * H z - c * K' z) =O[𝓝 (0:ℂ)] (fun z => z^(r+1)) := by
    simpa only [mul_sub] using hhk.const_mul_left c
  have h₂ : (fun z => F (c*H z) - F (c*K' z)) =O[𝓝 (0:ℂ)] (fun z => z^(r+1)) :=
    (hF.hasStrictFDerivAt.isBigO_sub.comp_tendsto (ht.prodMk_nhds hu)).trans hd
  refine ((h₁.add h₂).const_mul_left (-2)).congr_left (fun z => ?_)
  rw [show -H z/2 = c * H z by unfold c; ring,show -K' z/2 = c * K' z by unfold c; ring]
  ring

#print axioms conjugate_difference
end ArnoldGerms.Disk
