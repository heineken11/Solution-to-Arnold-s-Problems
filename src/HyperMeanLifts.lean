import HyperMeanRetract

/-! The integer ambiguity of an argument lift, and the exact period of the
additive parameter on the exponential model circle. -/
noncomputable section
namespace ArnoldHyper.MeanAlign
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff
variable {D c : ℝ} {m : ℤ} {u l : ℝ → ℝ}

private lemma periodic_step (hD : 1 < D) (hc : ExpModel.mean D c = 1/m) (k : ℤ) (s : ℝ) :
    ExpModel.u D c (s+k*(2*π)) = ExpModel.u D c s + k*(2*π)/m := by
  have hh := (ExpModel.p_per hD c).zsmul (2*k) s
  rw [zsmul_eq_mul, show (↑(2*k:ℤ):ℝ)*π = k*(2*π) by push_cast; ring] at hh
  rw [ExpModel.u, ExpModel.u, hh,hc]
  ring

/-- Replacing the lifted argument by its translate through k full turns
changes the mean translation parameter by exactly -2πk/m. -/
theorem offset_shift (hD : 1 < D) (hm : 2 ≤ m) (hc : ExpModel.mean D c = 1/m)
    (h : Data D (m*(2*π)) u l) (k : ℤ) :
    offset D c (m*(2*π)) (fun s => u (s-k*(2*π))) =
      offset D c (m*(2*π)) u - k*(2*π)/m := by
  let T := (m:ℝ)*(2*π)
  let r := (k:ℝ)*(2*π)
  let f (s : ℝ) := u s - ExpModel.u D c s
  have hp0 : T ≠ 0 := by
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    exact mul_ne_zero (by linarith) (by positivity)
  have hg := ExpModel.data hD hm hc
  have hper : Periodic f T := by
    intro x
    unfold f T
    rw [h.step, hg.step]
    ring
  have hf : Continuous f := h.smu.continuous.sub hg.smu.continuous
  have he (s : ℝ) : u (s-k*(2*π)) - ExpModel.u D c s = f (s-r) - r/m := by
    have hh := periodic_step hD hc k (s-r)
    change ExpModel.u D c (s-r+r) = ExpModel.u D c (s-r) + r/m at hh
    rw [sub_add_cancel] at hh
    unfold f
    rw [hh]
    unfold r
    ring
  change (∫ s in (0:ℝ)..T, u (s-k*(2*π)) - ExpModel.u D c s) / T =
    (∫ s in (0:ℝ)..T, f s) / T - r/m
  simp_rw [he]
  have hi : Continuous (fun x : ℝ => f (x-r)) := hf.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,smul_eq_mul,sub_zero,
    intervalIntegral.integral_comp_sub_right f,show T-r = 0-r+T by ring,
    hper.intervalIntegral_add_eq _ 0,zero_add]
  rw [sub_div, mul_div_cancel_left₀ _ hp0]

/-- The angular parametrization and the model log-radius remain synchronized
under every shift of the lift. -/
theorem aligned_lift (hD : 1 < D) (hm : 2 ≤ m) (hc : ExpModel.mean D c = 1/m)
    (h : Data D (m*(2*π)) u l) (k : ℤ) (s : ℝ) :
    aligned D c (m*(2*π)) (fun y => u (y-k*(2*π))) s =
      aligned D c (m*(2*π)) u (s-k*(2*π)) ∧
      ExpModel.L D c s = ExpModel.L D c (s-k*(2*π)) := by
  constructor
  · have hh := periodic_step hD hc k (s-k*(2*π))
    rw [sub_add_cancel] at hh
    rw [aligned,aligned,offset_shift hD hm hc h k,hh]
    ring
  · simp only [ExpModel.L,ExpModel.center,ExpModel.L₀,Real.sin_sub_int_mul_two_pi]

private theorem translated_valid (g : Data D (m*(2*π)) (ExpModel.u D c) (ExpModel.L D c))
    (a : ℝ) :
    Data D (m*(2*π)) (fun s => ExpModel.u D c s + a) (ExpModel.L D c) := by
  obtain ⟨x,hx⟩ := g.bij.2 (-a)
  have he : (fun s => ExpModel.u D c s + a) = shift (ExpModel.u D c) x := by
    funext s
    rw [shift,hx,sub_neg_eq_add]
  rw [he]
  exact g.shift_valid _

def target (D c a : ℝ) := rebuild D (fun s => ExpModel.u D c s + a) (ExpModel.L D c)

/-- The target functions indexed by a and b agree precisely when the additive
parameters differ by an integral multiple of 2π/m. -/
theorem target_eq_iff (hD : 1 < D) (hm : 2 ≤ m) (hc : ExpModel.mean D c = 1/m)
    (a b : ℝ) :
    target D c a = target D c b ↔ ∃ k : ℤ, b = a + k*(2*π)/m := by
  let A (s : ℝ) := ExpModel.u D c s + a
  let B (s : ℝ) := ExpModel.u D c s + b
  have hg := ExpModel.data hD hm hc
  have ha : Data D (m*(2*π)) A (ExpModel.L D c) := translated_valid hg a
  have hb : Data D (m*(2*π)) B (ExpModel.L D c) := translated_valid hg b
  change rebuild D A (ExpModel.L D c) = rebuild D B (ExpModel.L D c) ↔ _
  constructor
  · intro he
    have h := ha.phase hD
    rw [he] at h
    obtain ⟨⟨k,hk⟩,_⟩ := h.unique (hb.phase hD)
    refine ⟨k,?_⟩
    have h1 := invFun_eq (ha.bij.2 0)
    have h2 := invFun_eq (hb.bij.2 0)
    rw [hk] at h1
    change ExpModel.u D c (invFun B 0 + k*(2*π)) + a = 0 at h1
    change ExpModel.u D c (invFun B 0) + b = 0 at h2
    rw [periodic_step hD hc] at h1
    linarith
  · rintro ⟨k,hk⟩
    funext x
    have hi : invFun A x = invFun B x + k*(2*π) := by
      apply ha.bij.1
      rw [invFun_eq (ha.bij.2 x)]
      have hh := invFun_eq (hb.bij.2 x)
      change ExpModel.u D c (invFun B x) + b = x at hh
      change x = ExpModel.u D c (invFun B x + k*(2*π)) + a
      rw [periodic_step hD hc]
      linarith
    simp only [rebuild,hi,ExpModel.L,ExpModel.center,ExpModel.L₀,Real.sin_add_int_mul_two_pi]

#print axioms offset_shift
#print axioms aligned_lift
#print axioms target_eq_iff
end ArnoldHyper.MeanAlign
