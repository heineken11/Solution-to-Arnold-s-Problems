import GermsComposition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Arnold 1992-5 — two locally invertible holomorphic germs
The construction uses a new, truncated coefficient majorant in place of
inverting a disk-algebra operator. The statement below uses actual function
composition and mathlib's analytic order at zero, not an abstract jet model.
-/
set_option maxHeartbeats 850000
noncomputable section
namespace ArnoldGerms
open PowerSeries Filter Topology Finset

def LocalInverse (f : Fn) : Prop :=
  ∃ g : Fn, AnalyticAt ℂ g 0 ∧ (∀ᶠ z in 𝓝 0, g (f z) = z) ∧ (∀ᶠ z in 𝓝 0, f (g z) = z)

theorem local_inverse {f : Fn} (hf : Anal f) (hz : f 0 = 0) (hd : deriv f 0 ≠ 0) :
    LocalInverse f := by
  have hs : HasStrictDerivAt f (deriv f 0) 0 := by
    obtain ⟨p,hp⟩ := hf
    rw [hp.deriv]
    exact hp.hasStrictDerivAt
  have he := hs.hasStrictFDerivAt_equiv hd
  refine ⟨he.localInverse _ _ _,?_,he.eventually_left_inverse,?_⟩
  · have hi := (he.toOpenPartialHomeomorph f).analyticAt_symm'
      he.mem_toOpenPartialHomeomorph_source hf he.hasFDerivAt.fderiv
    change AnalyticAt ℂ (he.localInverse _ _ _) (f 0) at hi
    rwa [hz] at hi
  · have hi := he.eventually_right_inverse
    rwa [hz] at hi

def maxAnalytic (L : Bool → Fn) (n : ℕ) : ℕ :=
  (List.finite_length_eq Bool n).toFinset.sup
    (fun w => analyticOrderNatAt (wordFun L w - id) 0)

theorem attained_analytic (L : Bool → Fn) (n : ℕ) :
    ∃ w : Word, w.length = n ∧ maxAnalytic L n = analyticOrderNatAt (wordFun L w - id) 0 := by
  have hn : (List.finite_length_eq Bool n).toFinset.Nonempty :=
    ⟨List.replicate n true, (List.finite_length_eq Bool n).mem_toFinset.mpr List.length_replicate⟩
  obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_sup _ hn
    (fun w => analyticOrderNatAt (wordFun L w - id) 0)
  exact ⟨w, (List.finite_length_eq Bool n).mem_toFinset.mp hw, he⟩

namespace Controlled

def L (A : ℕ → ℝ) (a : Bool) : Fn := (series (generators (limit A) a)).sum

theorem uniform_coeff (A : ℕ → ℝ) (a : Bool) (n : ℕ) :
    ‖coeff n (generators (limit A) a)‖ ≤ 2 := by
  have hb : ‖b‖ = 2 := by simp [b]
  cases a
  · rw [generators,coeff_scale_subst,norm_mul,norm_pow,norm_inv,hb]
    have hn : ‖coeff n (limit A)‖ ≤ J (limit A) (n+1) :=
      single_le_sum (f := fun i => ‖coeff i (limit A)‖) (fun _ _ => norm_nonneg _)
        (mem_range.mpr (Nat.lt_succ_self _))
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans (hn.trans (limit_bound A _))
  · rw [generators,coeff_smul,norm_smul,hb,coeff_X]
    split <;> norm_num

theorem realization (A : ℕ → ℝ) (a : Bool) :
    HasFPowerSeriesAt (L A a) (series (generators (limit A) a)) 0 := by
  let p := series (generators (limit A) a)
  have he : (1:ENNReal) ≤ p.radius := by
    have hr := p.le_radius_of_bound 2 (r := 1) (fun n => by
      simpa only [p,series,FormalMultilinearSeries.ofScalars_norm,NNReal.coe_one,one_pow,mul_one]
        using uniform_coeff A a n)
    rwa [ENNReal.coe_one] at hr
  exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos he)).hasFPowerSeriesAt

theorem realized (A : ℕ → ℝ) :
    (fun a => tay (L A a)) = generators (limit A) :=
  funext fun a => tay_of_series (realization A a)

theorem good (A : ℕ → ℝ) (a : Bool) :
    Anal (L A a) ∧ L A a 0 = 0 ∧ deriv (L A a) 0 ≠ 0 ∧ LocalInverse (L A a) := by
  have ha := (realization A a).analyticAt
  have he : tay (L A a) = generators (limit A) a := congrFun (realized A) a
  have hz : L A a 0 = 0 := by
    rw [← tay_zero (L A a),he]
    exact generator_fix (limit_tang A).1 a
  have hd : deriv (L A a) 0 ≠ 0 := by
    rw [← tay_one ha,he]
    exact generator_linear (limit_tang A) a
  exact ⟨ha,hz,hd,local_inverse ha hz hd⟩

theorem analytic_word (A : ℕ → ℝ) (w : Word) :
    Anal (wordFun (L A) w) ∧ wordFun (L A) w 0 = 0 ∧
    analyticOrderAt (wordFun (L A) w - id) 0 = order (run (limit A) w - X) := by
  have hg : ∀ a, Anal (L A a) ∧ L A a 0 = 0 :=
    fun a => ⟨(good A a).1,(good A a).2.1⟩
  refine ⟨(bridge hg w).1,(bridge hg w).2.1,?_⟩
  rw [displacement hg,realized]

theorem maximum_eq (A : ℕ → ℝ) (n : ℕ) :
    maxAnalytic (L A) n = maxMult (generators (limit A)) n := by
  apply Finset.sup_congr rfl
  intro w _
  unfold analyticOrderNatAt
  rw [(analytic_word A w).2.2]
  rfl

end Controlled

open Controlled in
/-- The affirmative one-variable holomorphic answer to Arnold 1992-5. Every
nonempty composition has a finite fixed point multiplicity at the origin.
Relative to any given nonnegative real sequence, the maximum grows without
bound along a strictly increasing sequence of positive word lengths. -/
theorem analytic_1992_5 (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) :
    ∃ letters : Bool → ℂ → ℂ,
      (∀ a, AnalyticAt ℂ (letters a) 0 ∧ letters a 0 = 0 ∧ deriv (letters a) 0 ≠ 0 ∧
        LocalInverse (letters a)) ∧
      (∀ w : List Bool, w ≠ [] → AnalyticAt ℂ (wordFun letters w) 0 ∧
        wordFun letters w 0 = 0 ∧ analyticOrderAt (wordFun letters w - id) 0 < ⊤) ∧
      ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ j, 0 < N j) ∧
        Tendsto (fun j => (maxAnalytic letters (N j) : ℝ) / (1 + A (N j))) atTop atTop := by
  refine ⟨L A, good A, ?_, fun j => (Controlled.seq A j).len,
    Controlled.increase_len A, fun j => (Controlled.seq A j).positive, ?_⟩
  · intro w hw
    obtain ⟨ha,hz,he⟩ := analytic_word A w
    refine ⟨ha,hz,?_⟩
    rw [he]
    exact Controlled.finite_order A w hw
  apply tendsto_atTop.mpr
  intro p
  obtain ⟨n,hn⟩ := exists_nat_gt p
  apply eventually_atTop.mpr
  refine ⟨n, ?_⟩
  intro j hj
  rw [maximum_eq]
  have hpos : 0 < 1 + A (Controlled.seq A j).len := add_pos_of_pos_of_nonneg one_pos (hA _)
  have he : (Controlled.seq A (j+1)).d + 1 ≤ maxMult (generators (Controlled.limit A))
      (Controlled.seq A j).len := by
    rw [← Controlled.selected_order A j]
    exact le_maxMult _ _
  have bound : ((j:ℝ)+1) < maxMult (generators (Controlled.limit A))
      (Controlled.seq A j).len / (1 + A (Controlled.seq A j).len) :=
    (lt_div_iff₀ hpos).mpr ((Controlled.step A j).bound.trans_le (Nat.cast_le.mpr
      ((Nat.le_succ _).trans he)))
  exact le_trans (show p ≤ (j:ℝ) + 1 by
    have hh : (n:ℝ) ≤ j := Nat.cast_le.mpr hj
    linarith) bound.le

#print axioms attained_analytic
#print axioms analytic_1992_5
end ArnoldGerms
