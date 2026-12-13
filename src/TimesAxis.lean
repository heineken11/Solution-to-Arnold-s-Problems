import FlowBase
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp

/-! Any reversing homeomorphism sends the central contracting strip into an expanding
strip and its two boundary coordinates sum to twice an odd integer. -/
noncomputable section
namespace Arnold1996.Sample
open Topology Set Filter
open scoped Real

abbrev Space := ℝ × ℂ
abbrev Rev (t : ℝ) (H : Space ≃ₜ Space) : Prop :=
  ∀ p, H (phi t p) = phi (-t) (H p)
def axis (H : Space ≃ₜ Space) (x : ℝ) := (H (x,0)).1

theorem rev_neg {t : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) : Rev (-t) H := by
  intro p
  have he := h (phi (-t) p)
  rw [← phi_add, add_neg_cancel, phi_zero] at he
  rw [he, ← phi_add, neg_add_cancel, phi_zero]

theorem rev_symm {t : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) : Rev t H.symm := by
  intro p
  apply H.injective
  rw [H.apply_symm_apply, rev_neg h, neg_neg, H.apply_symm_apply]

def mult (t x : ℝ) := Complex.exp ((t : ℂ) * lam x)

theorem contract_iff (t x : ℝ) :
    ‖mult t x‖ < 1 ↔ 0 < t * Real.cos (π*x) := by
  rw [mult, Complex.norm_exp, Real.exp_lt_one_iff, Complex.re_ofReal_mul, lam_re, mul_neg,
    neg_lt_zero]

theorem rev_pow {t : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) (x : ℝ) (z : ℂ) (n : ℕ) :
    H (x, mult t x ^ n * z) =
    ((H (x,z)).1, mult (-t) (H (x,z)).1 ^ n * (H (x,z)).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    change H (phi t (x, mult t x ^ n * z)) = _
    rw [h, ih, pow_succ', mul_assoc]
    rfl

theorem contract_image {t x : ℝ} {H : Space ≃ₜ Space} (h : Rev t H)
    (hx : 0 < t * Real.cos (π*x)) :
    (∀ z : ℂ, (H (x,z)).1 = axis H x) ∧ (H (x,0)).2 = 0 ∧
      0 < -t * Real.cos (π*axis H x) := by
  have lim (z : ℂ) : Tendsto (fun n : ℕ =>
      ((H (x,z)).1, mult (-t) (H (x,z)).1 ^ n * (H (x,z)).2)) atTop (𝓝 (H (x,0))) := by
    have hz : Tendsto (fun n : ℕ => mult t x ^ n * z) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((contract_iff _ _).mpr hx)).mul_const z
    have hl := H.continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := x)).prodMk_nhds hz)
    simpa only [Function.comp_def, rev_pow h] using hl
  have fst (z : ℂ) : (H (x,z)).1 = axis H x :=
    by
      have hh : Tendsto (fun _ : ℕ => (H (x,z)).1) atTop (𝓝 (axis H x)) := (lim z).fst_nhds
      exact tendsto_nhds_unique tendsto_const_nhds hh
  have snd (z : ℂ) : Tendsto (fun n : ℕ =>
      mult (-t) (axis H x) ^ n * (H (x,z)).2) atTop (𝓝 (H (x,0)).2) := by
    simpa only [fst z] using (lim z).snd_nhds
  have hd : (H (x,1)).2 - (H (x,0)).2 ≠ 0 := by
    intro he
    have ha := H.injective (Prod.ext (fst 1) (sub_eq_zero.mp he))
    exact one_ne_zero (congrArg Prod.snd ha)
  have hc : Tendsto (fun n : ℕ => mult (-t) (axis H x) ^ n) atTop (𝓝 0) := by
    have hh := ((snd 1).sub (snd 0)).div_const ((H (x,1)).2 - (H (x,0)).2)
    simpa only [sub_self, zero_div, ← mul_sub, mul_div_cancel_right₀ _ hd] using hh
  have hl := hc.mul_const (H (x,0)).2
  rw [zero_mul] at hl
  exact ⟨fst, tendsto_nhds_unique (snd 0) hl,
    (contract_iff _ _).mp (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hc)⟩

theorem rev_root {t x : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) (ht : 0 < t)
    (hx : Real.cos (π*x) = 0) (hz : (H (x,0)).2 = 0) :
    Real.cos (π * axis H x) = 0 := by
  have hh : axis H.symm (axis H x) = x := by
    have he : (axis H x, 0) = H (x,0) := Prod.ext rfl hz.symm
    change (H.symm (axis H x,0)).1 = x
    rw [he, H.symm_apply_apply]
  by_contra hn
  rcases lt_or_gt_of_ne hn with hn|hn
  · have hh' := (contract_image (rev_neg (rev_symm h)) (mul_pos_of_neg_of_neg
      (neg_lt_zero.mpr ht) hn)).2.2
    rw [hh,hx,mul_zero] at hh'
    exact (lt_irrefl _ hh')
  · have hh' := (contract_image (rev_symm h) (mul_pos ht hn)).2.2
    rw [hh,hx,mul_zero] at hh'
    exact (lt_irrefl _ hh')

def lo : ℝ := -(1/2)
def hi : ℝ := 1/2

theorem lo_lt_hi : lo < hi := by norm_num [lo, hi]

theorem lo_root : Real.cos (π*lo) = 0 := by
  rw [lo, mul_neg, Real.cos_neg, show π*(1/2) = π/2 by ring, Real.cos_pi_div_two]

theorem hi_root : Real.cos (π*hi) = 0 := by
  rw [hi, show π*(1/2) = π/2 by ring, Real.cos_pi_div_two]

theorem axis_cont (H : Space ≃ₜ Space) : Continuous (axis H) :=
  (H.continuous.comp (continuous_id.prodMk continuous_const)).fst

theorem interior {t x : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) (ht : 0 < t)
    (hx : x ∈ Ioo lo hi) :
    (∀ z : ℂ, (H (x,z)).1 = axis H x) ∧ (H (x,0)).2 = 0 ∧
      Real.cos (π*axis H x) < 0 := by
  have hc : 0 < Real.cos (π*x) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have h1 := mul_lt_mul_of_pos_left hx.1 Real.pi_pos
      unfold lo at h1
      linarith
    · have h2 := mul_lt_mul_of_pos_left hx.2 Real.pi_pos
      unfold hi at h2
      linarith
  obtain ⟨h1,h2,h3⟩ := contract_image h (mul_pos ht hc)
  exact ⟨h1,h2,lt_of_not_ge (fun h4 => (not_le_of_gt h3)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) h4))⟩

theorem closed_strip {t x : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) (ht : 0 < t)
    (hx : x ∈ Icc lo hi) :
    (∀ z : ℂ, (H (x,z)).1 = axis H x) ∧ (H (x,0)).2 = 0 := by
  rw [← closure_Ioo lo_lt_hi.ne] at hx
  constructor
  · intro z
    have he : EqOn (fun s => (H (s,z)).1) (axis H) (Ioo lo hi) :=
      fun _ hs => (interior h ht hs).1 z
    exact he.closure (H.continuous.comp (continuous_id.prodMk continuous_const)).fst
      (axis_cont H) hx
  · have he : EqOn (fun s => (H (s,0)).2) (fun _ => 0) (Ioo lo hi) :=
      fun _ hs => (interior h ht hs).2.1
    exact he.closure (H.continuous.comp (continuous_id.prodMk continuous_const)).snd
      continuous_const hx

theorem strip_nonzero {t x : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) (ht : 0 < t)
    (hx : x ∈ Icc lo hi) {z : ℂ} (hz : z ≠ 0) : (H (x,z)).2 ≠ 0 := by
  intro h0
  obtain ⟨h1,h2⟩ := closed_strip h ht hx
  exact hz (congrArg Prod.snd (H.injective (Prod.ext (h1 z) (h0.trans h2.symm))))

theorem between {t a b : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) (ht : 0 < t)
    (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (hab : (a = lo ∧ b = hi) ∨ (a = hi ∧ b = lo))
    (y : ℝ) (hy : axis H a < y) (hy' : y < axis H b) : Real.cos (π*y) < 0 := by
  obtain ⟨x, hx, rfl⟩ := isPreconnected_Icc.intermediate_value ha hb
    (axis_cont H).continuousOn (show y ∈ Icc (axis H a) (axis H b) from ⟨hy.le,hy'.le⟩)
  have hxa : x ≠ a := by intro he; rw [he] at hy; exact lt_irrefl _ hy
  have hxb : x ≠ b := by intro he; rw [he] at hy'; exact lt_irrefl _ hy'
  have hi' : x ∈ Ioo lo hi := by
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨lt_of_le_of_ne hx.1 hxa.symm,lt_of_le_of_ne hx.2 hxb⟩
    · exact ⟨lt_of_le_of_ne hx.1 hxb.symm,lt_of_le_of_ne hx.2 hxa⟩
  exact (interior h ht hi').2.2

theorem root_half {x : ℝ} (hx : Real.cos (π*x) = 0) : ∃ k : ℤ, x = k + (1/2 : ℝ) := by
  obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp hx
  refine ⟨k, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
  rw [hk]
  ring

theorem odd_mid {u v : ℝ} (hu : Real.cos (π*u) = 0) (hv : Real.cos (π*v) = 0)
    (huv : u < v) (hc : ∀ y, u < y → y < v → Real.cos (π*y) < 0) :
    ∃ q : ℤ, Odd q ∧ u+v = 2*(q : ℝ) := by
  obtain ⟨k,rfl⟩ := root_half hu
  obtain ⟨j,rfl⟩ := root_half hv
  have hkj : k < j := by exact_mod_cast (show (k : ℝ) < j by linarith)
  have he : j = k+1 := by
    by_contra hn
    have hg : (k : ℝ)+1 < j := by exact_mod_cast (show k+1 < j by omega)
    have hh := hc ((k : ℝ)+1+1/2) (by linarith) (by linarith)
    have h0 : Real.cos (π*((k : ℝ)+1+1/2)) = 0 := Real.cos_eq_zero_iff.mpr
      (show ∃ n : ℤ, π*((k : ℝ)+1+1/2) = (2 * n + 1) * π / 2 from
        ⟨k+1,by push_cast; ring⟩)
    exact (ne_of_lt hh) h0
  subst j
  refine ⟨k+1,?_,by push_cast; ring⟩
  rcases Int.even_or_odd (k+1) with hev|ho
  · obtain ⟨m,hm⟩ := hev
    have hneg := hc ((k+1 : ℤ) : ℝ) (by push_cast; linarith) (by linarith)
    rw [hm, Int.cast_add, show π*((m : ℝ)+m) = m*(2*π) by ring, Real.cos_int_mul_two_pi] at hneg
    linarith
  · exact ho

theorem centers {t : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) (ht : 0 < t) :
    ∃ q : ℤ, Odd q ∧ axis H lo + axis H hi = 2*(q : ℝ) := by
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl,lo_lt_hi.le⟩
  have hhi : hi ∈ Icc lo hi := ⟨lo_lt_hi.le,le_rfl⟩
  have hl := (closed_strip h ht hlo).2
  have hr := (closed_strip h ht hhi).2
  have hl' := rev_root h ht lo_root hl
  have hr' := rev_root h ht hi_root hr
  have hh : axis H lo ≠ axis H hi := fun he =>
    lo_lt_hi.ne (congrArg Prod.fst (H.injective (Prod.ext he (hl.trans hr.symm))))
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · exact odd_mid hl' hr' hlt (between h ht hlo hhi (Or.inl ⟨rfl,rfl⟩))
  · rw [add_comm]
    exact odd_mid hr' hl' hgt (between h ht hhi hlo (Or.inr ⟨rfl,rfl⟩))

end Arnold1996.Sample
