import LowClass
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D t : ℝ} {F G : ℝ → ℝ}

/-- The first stage of the deformation keeps the prescribed simple zeros fixed. -/
def fixedBlend (D t : ℝ) (F G : ℝ → ℝ) (x : ℝ) :=
  F x * (1 - t + t * (ratio G F x) ^ D⁻¹) ^ D

theorem fixedBlend_zero (D : ℝ) (F G : ℝ → ℝ) : fixedBlend D 0 F G = F := by
  ext x
  simp [fixedBlend]

theorem fixedBlend_one (hd : D ≠ 0) (hz : ∀ x, F x = 0 ↔ G x = 0)
    (hp : ∀ x, 0 < ratio G F x) : fixedBlend D 1 F G = G := by
  ext x
  simp only [fixedBlend,sub_self,one_mul,zero_add]
  rw [Real.rpow_inv_rpow (hp x).le hd,ratio]
  by_cases h : F x = 0
  · simp [h, (hz x).mp h]
  · rw [if_neg h, mul_div_cancel₀ _ h]

theorem fixedBlend_self (D t : ℝ) (hf : Hyper D F) : fixedBlend D t F F = F := by
  ext x
  have he : ratio F F x = 1 := by
    unfold ratio
    split_ifs with h
    · exact div_self (hf.simple h)
    · exact div_self h
  simp [fixedBlend,he]

theorem fixedBlend_hyper (hd : D ≠ 0) (hf : Hyper D F) (hg : Hyper D G)
    (hz : ∀ x, F x = 0 ↔ G x = 0) (hp : ∀ x, 0 < ratio G F x)
    (ht : t ∈ Icc (0:ℝ) 1) : Hyper D (fixedBlend D t F G) := by
  let u := fun x => ratio G F x ^ D⁻¹
  let v : ℝ → ℝ := fun _ => 1
  let b := blend t v u
  have hu : ContDiff ℝ ∞ u := (smooth_ratio hf hg hz).rpow_const_of_ne (fun x => (hp x).ne')
  have hv : ContDiff ℝ ∞ v := contDiff_const
  have hb : ContDiff ℝ ∞ b := (contDiff_const.mul hv).add (contDiff_const.mul hu)
  have hp' : ∀ x, 0 < u x := fun x => Real.rpow_pos_of_pos (hp x) _
  have he (x : ℝ) : 0 < b x := blend_pos ht one_pos (hp' x)
  have hp'' : Periodic u (2*π) := fun x => by unfold u; rw [ratio_periodic hf hg]
  have hid : (fun x => F x * u x ^ D) = G := by
    funext x
    simpa only [fixedBlend,sub_self,one_mul,zero_add,u] using congrFun (fixedBlend_one hd hz hp) x
  have hr : fixedBlend D t F G = fun x => F x * b x ^ D := by
    ext x; simp [fixedBlend, b,blend,v,u]
  rw [hr]
  refine ⟨hf.sm.mul (hb.rpow_const_of_ne fun x => (he x).ne'),?_,?_⟩
  · intro x
    simp only [b,blend,v,hf.per x,hp'' x]
  intro x
  rw [weighted_test D hf.sm hb he]
  have hw : weightTest D F v x < 0 := by
    simpa [weightTest, v] using hf.neg x
  have hq := (weighted_test D hf.sm hu hp' x).mp (by rw [hid]; exact hg.neg x)
  unfold b
  rw [weight_blend D _ F hv hu]
  linarith [blend_pos ht (neg_pos.mpr hw) (neg_pos.mpr hq)]

theorem fixedBlend_jets {S : Type} [TopologicalSpace S] {f g : S → ℝ → ℝ} {a : S → ℝ}
    (D : ℝ) (hf : Jets f) (hr : Jets (fun s => ratio (g s) (f s)))
    (hp : ∀ s x, 0 < ratio (g s) (f s) x) (ha : Continuous a)
    (ht : ∀ s, a s ∈ Icc (0:ℝ) 1) : Jets (fun s => fixedBlend D (a s) (f s) (g s)) := by
  have hb := (Jets.const ((continuous_const (y:=(1:ℝ))).sub ha)).add
    ((Jets.const ha).mul (hr.power hp D⁻¹))
  apply hf.mul
  apply hb.power
  intro s x
  simpa only [mul_one] using blend_pos (ht s) one_pos (Real.rpow_pos_of_pos (hp s x) D⁻¹)

#print axioms fixedBlend_hyper
#print axioms fixedBlend_jets
end ArnoldHyper


