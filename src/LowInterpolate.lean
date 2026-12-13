import LowDivision

/-! # Smooth hyperbolic interpolation with prescribed simple zeros

Multiplying a profile F by a positive weight to the power D makes the
determinant, up to a positive factor, linear in the weight and its derivatives.
This identity remains valid at zeros of F.
-/
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {F G u v : ℝ → ℝ}

def weightTest (D : ℝ) (F u : ℝ → ℝ) (x : ℝ) :=
  det D F x * u x + 2*D*(D-1)*F x*deriv F x*deriv u x +
    D^2*(D-1)*F x^2*deriv (deriv u) x

theorem weighted_det (D : ℝ) (hf : ContDiff ℝ ∞ F) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x, 0 < u x) (x : ℝ) :
    det D (fun s => F s * u s ^ D) x = (u x ^ D)^2 / u x * weightTest D F u x := by
  have dh (t : ℝ) := (diff hu t).rpow_const (p:=D) (Or.inl (hp t).ne')
  have hd : deriv (fun s => F s * u s ^ D) =
      fun s => deriv F s * u s ^ D + F s * (deriv u s * D * u s ^ (D-1)) :=
    funext fun s => ((diff hf s).fun_mul (dh s)).deriv
  have he := (((diff (contDiff_infty_iff_deriv.mp hf).2 x).fun_mul (dh x)).fun_add
    ((diff hf x).fun_mul (((diff (contDiff_infty_iff_deriv.mp hu).2 x).mul_const D).fun_mul
      ((diff hu x).rpow_const (p:=D-1) (Or.inl (hp x).ne'))))).deriv
  unfold weightTest det
  rw [hd, he]
  dsimp only
  rw [Real.rpow_sub_one (hp x).ne' (D-1), Real.rpow_sub_one (hp x).ne' D]
  have hx := (hp x).ne'
  field_simp
  ring

theorem weighted_test (D : ℝ) (hf : ContDiff ℝ ∞ F) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x, 0 < u x) (x : ℝ) :
    det D (fun s => F s * u s ^ D) x < 0 ↔ weightTest D F u x < 0 := by
  rw [weighted_det D hf hu hp]
  have hpos := div_pos (sq_pos_of_pos (Real.rpow_pos_of_pos (hp x) D)) (hp x)
  exact ⟨fun h => lt_of_not_ge (fun k => h.not_ge (mul_nonneg hpos.le k)),
    fun h => mul_neg_of_pos_of_neg hpos h⟩

theorem weight_blend (D t : ℝ) (F : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    weightTest D F (blend t u v) x =
      (1-t) * weightTest D F u x + t * weightTest D F v x := by
  have hd : deriv (blend t u v) = blend t (deriv u) (deriv v) :=
    funext (blend_deriv t hu hv)
  unfold weightTest
  rw [hd, blend_deriv t (contDiff_infty_iff_deriv.mp hu).2
    (contDiff_infty_iff_deriv.mp hv).2]
  unfold blend
  ring

theorem weight_path (hf : Hyper D F) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x, 0 < u x) (ht : Periodic u (2*π))
    (hg : Hyper D (fun s => F s * u s ^ D)) :
    JoinedSmooth D F (fun s => F s * u s ^ D) := by
  let v : ℝ → ℝ := fun _ => 1
  let b (t : ℝ) := blend (time t) v u
  have hv : ContDiff ℝ ∞ v := contDiff_const
  have hb (t : ℝ) : ContDiff ℝ ∞ (b t) :=
    (contDiff_const.mul hv).add (contDiff_const.mul hu)
  have he (t x : ℝ) : 0 < b t x := blend_pos (time_mem t) one_pos (hp x)
  refine ⟨fun t x => F x * b t x ^ D, ?_, ?_, ?_, ?_⟩
  · exact (hf.sm.comp contDiff_snd).mul
      ((blend_sm hv hu).rpow_const_of_ne fun w => (he w.1 w.2).ne')
  · ext x; simp [b,blend,time,v]
  · ext x; simp [b,blend,time,v]
  intro t
  refine ⟨hf.sm.mul ((hb t).rpow_const_of_ne fun x => (he t x).ne'),?_,?_⟩
  · intro x
    simp only [b, blend, v, hf.per x,ht x]
  intro x
  rw [weighted_test D hf.sm (hb t) (he t)]
  have hw : weightTest D F v x < 0 := by
    simpa [weightTest, v] using hf.neg x
  have hq := (weighted_test D hf.sm hu hp x).mp (hg.neg x)
  unfold b
  rw [weight_blend D _ F hv hu]
  linarith [blend_pos (time_mem t) (neg_pos.mpr hw) (neg_pos.mpr hq)]

theorem join_fixed_roots (hd : D ≠ 0) (hf : Hyper D F) (hg : Hyper D G)
    (hz : ∀ x, F x = 0 ↔ G x = 0) (hp : 0 < F 0) (hq : 0 < G 0) :
    JoinedSmooth D F G := by
  have hs := smooth_ratio hf hg hz
  have hr : ∀ x, 0 < ratio G F x := by
    rcases sign_dichotomy hs.continuous (ratio_nonzero hf hg hz) with h|h
    · exact h
    · have h0 := h 0
      rw [ratio, if_neg hp.ne'] at h0
      exact ((div_pos hq hp).not_ge h0.le).elim
  let u := fun x => ratio G F x ^ D⁻¹
  have hu : ContDiff ℝ ∞ u := hs.rpow_const_of_ne (fun x => (hr x).ne')
  have hpos : ∀ x, 0 < u x := fun x => Real.rpow_pos_of_pos (hr x) _
  have ht : Periodic u (2*π) := fun x => by unfold u; rw [ratio_periodic hf hg]
  have hid : (fun x => F x * u x ^ D) = G := by
    ext x
    unfold u
    rw [Real.rpow_inv_rpow (hr x).le hd, ratio]
    by_cases h : F x = 0
    · simp [h, (hz x).mp h]
    · rw [if_neg h, mul_div_cancel₀ _ h]
  have h := weight_path hf hu hpos ht (by rw [hid]; exact hg)
  rw [hid] at h
  exact h

#print axioms join_fixed_roots
end ArnoldHyper
