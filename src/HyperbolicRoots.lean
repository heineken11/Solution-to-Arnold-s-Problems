import HyperbolicClass
import LowDegreeSigns
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {F G : ℝ → ℝ}

/-- Distinct directions, counted on a half-open fundamental interval. -/
def roots (F : ℝ → ℝ) (s : ℝ) := {x | x ∈ Ico s (s+2*π) ∧ F x = 0}

theorem crossing_left {f : ℝ → ℝ} (hc : ContDiff ℝ ∞ f) {x y : ℝ} (hxy : y < x)
    (hd : ∀ t, f t = f x → 0 < deriv f t) : f y < f x := by
  let g (s : ℝ) := -f (-s)
  have hg : ContDiff ℝ ∞ g := (hc.comp contDiff_id.neg).neg
  have hh (t : ℝ) (he : g t = g (-x)) : 0 < deriv g t := by
    have hu : f (-t) = f x := by simpa [g] using he
    have hd' : HasDerivAt g (-(deriv f (-t) * -1)) t :=
      ((diff hc (-t)).comp t (hasDerivAt_id' t).neg).neg
    rw [hd'.deriv]
    simpa using hd (-t) hu
  simpa [g] using crossing_pos hg (neg_lt_neg hxy) hh

theorem count_roots_of_increasing_crossings {A : ℝ → ℝ} {m : ℤ}
    (hs : ContDiff ℝ ∞ A)
    (hp : ∀ x, A (x + 2*π) = A x + m*(2*π))
    (hz : ∀ x, F x = 0 ↔ Real.sin (A x) = 0)
    (hd : ∀ x, F x = 0 → ∀ t, A t = A x → 0 < deriv A t) (s : ℝ) :
    (roots F s).ncard = (2*m).toNat := by
  let k := ⌈A s / π⌉
  have hi : k + 2*m = ⌈A (s+2*π) / π⌉ := by
    rw [hp, show (A s + ↑m*(2*π))/π = A s/π + ↑(2*m:ℤ) by
      push_cast; field_simp, Int.ceil_add_intCast]
  have himg : A '' roots F s = (fun n : ℤ => (n:ℝ)*π) '' (Ico k (k+2*m)) := by
    ext z
    constructor
    · rintro ⟨x, ⟨⟨hsx,hxs⟩,hx⟩,rfl⟩
      obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp ((hz x).mp hx)
      refine ⟨n, ⟨?_,?_⟩,hn⟩
      · change ⌈A s/π⌉ ≤ n
        rw [Int.ceil_le, div_le_iff₀ Real.pi_pos, hn]
        rcases hsx.eq_or_lt with he|hl
        · rw [he]
        · exact (crossing_left hs hl (hd x hx)).le
      · rw [hi, Int.lt_ceil, lt_div_iff₀ Real.pi_pos, hn]
        exact crossing_pos hs hxs (hd x hx)
    · rintro ⟨n, ⟨hn1,hn2⟩, rfl⟩
      have ha := (div_le_iff₀ Real.pi_pos).mp (Int.ceil_le.mp hn1)
      rw [hi,Int.lt_ceil,lt_div_iff₀ Real.pi_pos] at hn2
      obtain ⟨x, ⟨hx1,hx2⟩, hx⟩ := intermediate_value_Icc
        (show s ≤ s+2*π by linarith [Real.pi_pos]) hs.continuous.continuousOn
        (show (n:ℝ)*π ∈ Icc (A s) (A (s+2*π)) from ⟨ha,hn2.le⟩)
      exact ⟨x, ⟨⟨hx1,hx2.lt_of_ne (by intro h; rw [h] at hx; exact hn2.ne hx.symm)⟩,
        (hz x).mpr (Real.sin_eq_zero_iff.mpr ⟨n,hx.symm⟩)⟩,hx⟩
  have inj : InjOn A (roots F s) := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · exact ((crossing_pos hs h (hd x hx.2)).ne he).elim
    · exact h
    · exact ((crossing_pos hs h (hd y hy.2)).ne he.symm).elim
  have hi' : Injective (fun n : ℤ => (n:ℝ)*π) := fun a b he =>
    Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero he)
  rw [← Set.ncard_image_of_injOn inj, himg, ncard_image_of_injective _ hi',
    ← Finset.coe_Ico, ncard_coe_finset, Int.card_Ico, add_sub_cancel_left]

theorem Hyper.root_iff {p : ℝ} {A L : ℝ → ℝ}
    (hp : Phase D F p A L) (hd : D ≠ 0) (x : ℝ) :
    F x = 0 ↔ Real.sin (A x) = 0 := by
  have hh := hp.sin x
  constructor
  · intro hx
    rw [hx,mul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (Real.exp_ne_zero _)
  · intro hx
    rw [hx,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hd

theorem count_roots_positive (hf : Hyper D F) (hd : 0 < D) {m : ℤ}
    (hm : turn D F = m*(2*π)) (s : ℝ) : (roots F s).ncard = (2*m).toNat := by
  obtain ⟨A,L,h⟩ := hf.phase
  rw [hm] at h
  exact count_roots_of_increasing_crossings h.smA h.step (Hyper.root_iff h hd.ne')
    (fun x hx t ht => by rw [hf.at_root h hx t ht]; exact hd) s

theorem count_roots_negative (hf : Hyper D F) (hd : D < 0) {m : ℤ}
    (hm : turn D F = -(m*(2*π))) (s : ℝ) : (roots F s).ncard = (2*m).toNat := by
  obtain ⟨A,L,h⟩ := hf.phase
  refine count_roots_of_increasing_crossings h.smA.neg (fun x => ?_) (fun x => ?_) ?_ s
  · simp only [h.step,hm]; ring
  · simp only [Real.sin_neg, neg_eq_zero]
    exact Hyper.root_iff h hd.ne x
  · intro x hx t ht
    have hh : A t = A x := neg_injective ht
    change 0 < deriv (-A) t
    rw [deriv.neg,hf.at_root h hx t hh]
    exact neg_pos.mpr hd

#print axioms count_roots_positive
#print axioms count_roots_negative
end ArnoldHyper
