import FlowBase
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Intrinsic period characterization of the two extremal planes -/
noncomputable section
namespace Arnold1996
open scoped Real

/-- Return times away from the equilibrium axis. -/
theorem period_data {p : ℝ × ℂ} (hz : p.2 ≠ 0) (t : ℝ) :
    phi t p = p ↔ t * Real.cos (π*p.1) = 0 ∧ ∃ k : ℤ, t * p.1 = k := by
  have he : phi t p = p ↔ Complex.exp (t * lam p.1) = 1 := by
    constructor
    · intro h
      exact ((mul_left_eq_self₀.mp (congrArg Prod.snd h :
          Complex.exp (t * lam p.1) * p.2 = p.2)).resolve_right hz)
    · intro h
      exact Prod.ext rfl (show Complex.exp (t * lam p.1) * p.2 = p.2 by rw [h, one_mul])
  rw [he, Complex.exp_eq_one_iff]
  have hpi : 2 * π ≠ 0 := by positivity
  constructor
  · rintro ⟨k, hk⟩
    have hr := congrArg Complex.re hk
    have hi := congrArg Complex.im hk
    simp [Complex.mul_re, Complex.mul_im] at hr hi
    refine ⟨mul_eq_zero.mpr hr, k, mul_left_cancel₀ hpi ?_⟩
    linarith
  · rintro ⟨hr, k, hk⟩
    refine ⟨k, Complex.ext ?_ ?_⟩ <;> simp [Complex.mul_re, Complex.mul_im, ← hk]
    · exact mul_eq_zero.mp hr
    · ring

theorem fixed_one_iff (p : ℝ × ℂ) : phi 1 p = p ↔ p.2 = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨hc, k, hk⟩ := (period_data hn 1).mp h
    rw [one_mul] at hk hc
    have := Real.abs_cos_int_mul_pi k
    rw [← hk, mul_comm, hc, abs_zero] at this
    norm_num at this
  · intro h
    exact Prod.ext rfl (by simp [phi, h])

/-- Having return subgroup exactly twice the integers is a topological
property of the whole flow. -/
def periodTwo (p : ℝ × ℂ) : Prop :=
  ∀ t : ℝ, phi t p = p ↔ ∃ k : ℤ, t = 2 * k

theorem plane_periodTwo {x : ℝ} {z : ℂ} (hx : x = 1/2 ∨ x = -(1/2)) (hz : z ≠ 0) :
    periodTwo (x,z) := by
  have hc : Real.cos (π*x) = 0 := by
    rcases hx with rfl | rfl <;>
      simp only [mul_neg, Real.cos_neg, ← mul_div_assoc, mul_one, Real.cos_pi_div_two]
  intro t
  rw [period_data (p := (x,z)) hz]
  change ((t * Real.cos (π*x) = 0 ∧ ∃ k : ℤ, t*x = k) ↔ _)
  rw [hc, mul_zero, and_iff_right rfl]
  rcases hx with rfl | rfl
  · constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k, by linarith⟩
  · constructor <;> rintro ⟨k,h⟩ <;> exact ⟨-k, by push_cast; linarith⟩

theorem periodTwo_plane {p : ℝ × ℂ} (hp : periodTwo p) :
    p.1 = 1/2 ∨ p.1 = -(1/2) := by
  have hz : p.2 ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := (hp 1).mp ((fixed_one_iff p).mpr h)
    have hi : (1 : ℤ) = 2 * k := by exact_mod_cast hk
    omega
  have h2 := (hp 2).mpr ⟨1, by norm_num⟩
  obtain ⟨hc,k,hk⟩ := (period_data hz 2).mp h2
  have hc0 : Real.cos (π*p.1) = 0 := by linarith
  have hn : p.1 ≠ 0 := by intro h; simp [h] at hc0
  have hret : phi (1 / p.1) p = p := by
    rw [period_data hz, hc0, mul_zero]
    exact ⟨rfl, 1, by rw [one_div, inv_mul_cancel₀ hn, Int.cast_one]⟩
  obtain ⟨m,hm⟩ := (hp _).mp hret
  have hm' : (k : ℝ) * m = 1 := by
    have := (div_eq_iff hn).mp hm
    rw [← hk]
    linarith
  have hkm : k * m = 1 := by exact_mod_cast hm'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkm with h | h <;> rw [h] at hk <;>
    norm_num at hk
  · left; linarith
  · right; linarith

/-- A continuous injection suffices for the obstruction. -/
def ReversesFlow (H : ℝ × ℂ → ℝ × ℂ) : Prop :=
  ∀ t p, H (phi t p) = phi (-t) (H p)

theorem return_conjugacy {H : ℝ × ℂ → ℝ × ℂ} (hinj : Function.Injective H)
    (hr : ReversesFlow H) (p : ℝ × ℂ) (t : ℝ) :
    phi t (H p) = H p ↔ phi (-t) p = p := by
  rw [← hinj.eq_iff (a := phi (-t) p) (b := p), hr, neg_neg]

theorem periodTwo_map {H : ℝ × ℂ → ℝ × ℂ} (hinj : Function.Injective H)
    (hr : ReversesFlow H) {p : ℝ × ℂ} (hp : periodTwo p) :
    periodTwo (H p) := by
  intro t
  rw [return_conjugacy hinj hr, hp]
  constructor <;> rintro ⟨k,h⟩ <;> exact ⟨-k, by push_cast; linarith⟩

theorem preserves_axis {H : ℝ × ℂ → ℝ × ℂ} (hinj : Function.Injective H)
    (hr : ReversesFlow H) (x : ℝ) : (H (x,0)).2 = 0 := by
  rw [← fixed_one_iff, return_conjugacy hinj hr, phi_axis]
end Arnold1996
