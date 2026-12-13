import IterDefs

/-!
# Weighted axial cuts of odd-dimensional balls

The transversal degree j is treated by reflection when odd and a dilation
of the integration variable when even. Ignoring just the two endpoints
of the axial interval allows the zero-dimensional transversal as well.
-/
noncomputable section
namespace Arnold1987.Iter.BallSlice
open MeasureTheory Set
open scoped Classical
variable {d : ℕ} {e : ℝ} {X : Type} {A : (X → ℝ) → Prop}

def transverse (g : Transverse d → ℝ) (c : ℝ) : ℝ :=
  ∫ z : Transverse d, if ‖z‖^2 ≤ c then g z else 0

lemma odd_zero (g : Transverse d → ℝ) {j : ℕ}
    (hs : ∀ (c : ℝ) z, g (c • z) = c^j * g z) (hj : Odd j) (c : ℝ) :
    transverse g c = 0 := by
  let f := fun z : Transverse d => if ‖z‖^2 ≤ c then g z else 0
  have hn : ∀ z, g (-z) = -g z := by
    intro z
    simpa [hj.neg_pow] using hs (-1) z
  have h : (∫ z, f z) = -(∫ z, f z) := by
    rw [← integral_neg, ← integral_neg_eq_self f volume]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : ‖z‖^2 ≤ c <;> simp [f,hz,hn]
  change (∫ z, f z) = 0
  linarith

lemma scale (g : Transverse d → ℝ) {k : ℕ}
    (hs : ∀ (c : ℝ) z, g (c • z) = c^(2*k) * g z) {c : ℝ} (hc : 0 < c) :
    transverse g c = c^(d+k) * transverse g 1 := by
  let R := Real.sqrt c
  have hr : 0 < R := Real.sqrt_pos.mpr hc
  have hr2 : R^2 = c := Real.sq_sqrt hc.le
  let f := fun y : Transverse d => if ‖y‖^2 ≤ 1 then g (R • y) else 0
  calc
    transverse g c = ∫ y, f (R⁻¹ • y) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [f, smul_inv_smul₀ hr.ne', norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), mul_pow, inv_pow, hr2, inv_mul_le_iff₀ hc, mul_one]
    _ = R ^ Module.finrank ℝ (Transverse d) • ∫ y, f y :=
      Measure.integral_comp_inv_smul_of_nonneg volume f hr.le
    _ = R^(2*d) * (R^(2*k) * transverse g 1) := by
      rw [smul_eq_mul, finrank_euclideanSpace_fin]
      congr 1
      unfold transverse
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      by_cases h : ‖y‖^2 ≤ 1 <;> simp only [f, h, hs, if_true, if_false, mul_zero]
    _ = _ := by rw [← mul_assoc, pow_mul, pow_mul, hr2, pow_add]

lemma integrable (he : 0 < e) (a t : ℝ) {w : Axis d → ℝ} (hw : Continuous w) :
    Integrable (fun y => if y ∈ ball d e ∧ axisCut d a y ≤ t then w y else 0) := by
  apply ind_integrable (fun y => y ∈ ball d e ∧ axisCut d a y ≤ t) w e
  · exact (isClosed_le (f := fun y : Axis d => y.1^2 + ‖y.2‖^2) (by fun_prop)
      continuous_const).inter
      (isClosed_le (axisCut d a).continuous_of_finiteDimensional continuous_const)
  · exact fun y hy => polySlice_bound he y hy.1
  · exact hw

lemma slice (he : 0 < e) (a t : ℝ) (i : ℕ) {g : Transverse d → ℝ} (hg : Continuous g) :
    moment (ball d e) (axisCut d a) t (fun y => y.1^i * g y.2) =
      ∫ s : ℝ, if a*s ≤ t then s^i * transverse g (e^2-s^2) else 0 := by
  rw [moment,Measure.volume_eq_prod ℝ (Transverse d),
    integral_prod _ (integrable he a t (w := fun z : Axis d => z.1^i * g z.2) ((continuous_fst.pow i).mul (hg.comp continuous_snd)))]
  apply integral_congr_ae
  filter_upwards with s
  have hc : ∀ z, axisCut d a (s,z) = a*s := by intro z; rfl
  by_cases h : a*s ≤ t
  · rw [if_pos h,transverse,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    have hh : (s,z) ∈ ball d e ↔ ‖z‖^2 ≤ e^2-s^2 := by
      change s^2+‖z‖^2 ≤ e^2 ↔ _
      constructor <;> intro <;> linarith
    simp only [hc,h,hh,and_true]
    split <;> simp
  · simp only [hc,h,and_false,if_false,integral_zero]

def endpoint (e a t : ℝ) :=
  if 0 < a then max (-e) (min e (t/a)) else if 0 < -t then -e else e

lemma endpoint_ge (he : 0 < e) (a t : ℝ) : -e ≤ endpoint e a t := by
  unfold endpoint
  split
  · exact le_max_left _ _
  · split <;> linarith

lemma endpoint_iff (he : 0 < e) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) {s : ℝ}
    (hl : s ≠ -e) (hr : s ≠ e) :
    s ∈ Icc (-e) (endpoint e a t) ↔ 0 < e^2-s^2 ∧ a*s ≤ t := by
  have heq : 0 < e^2-s^2 ↔ -e < s ∧ s < e := by
    rw [show e^2-s^2 = (e-s)*(e+s) by ring,mul_pos_iff]
    constructor
    · rintro (⟨h,k⟩|⟨h,k⟩) <;> constructor <;> linarith
    · rintro ⟨h,k⟩
      left; constructor <;> linarith
  rw [heq,mem_Icc,endpoint]
  split
  · next hp =>
    rw [le_max_iff,le_min_iff,le_div_iff₀ hp,mul_comm s a]
    constructor
    · rintro ⟨h,k|⟨k,l⟩⟩
      · exact (hl (le_antisymm k h)).elim
      exact ⟨⟨lt_of_le_of_ne h (Ne.symm hl),lt_of_le_of_ne k hr⟩,l⟩
    · rintro ⟨⟨h,k⟩,l⟩
      exact ⟨h.le,Or.inr ⟨k.le,l⟩⟩
  · next hp =>
    have : a = 0 := le_antisymm (not_lt.mp hp) ha
    rw [this,zero_mul]
    split <;> constructor <;> rintro ⟨h,k⟩ <;> grind

lemma even_moment (he : 0 < e) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (i k : ℕ)
    {g : Transverse d → ℝ} (hg : Continuous g)
    (hs : ∀ (c : ℝ) z, g (c • z) = c^(2*k) * g z) :
    moment (ball d e) (axisCut d a) t (fun y => y.1^i * g y.2) =
      (∫ s in (-e)..endpoint e a t, (e^2-s^2)^(d+k) * s^i) * transverse g 1 := by
  rw [slice he _ _ _ hg,intervalIntegral.integral_of_le (endpoint_ge he a t),
    ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc,
    ← integral_mul_const]
  have hne (r : ℝ) : ∀ᵐ s : ℝ, s ≠ r := by rw [ae_iff]; simp
  apply integral_congr_ae
  filter_upwards [hne (-e),hne e] with s hl hr
  by_cases hx : 0 < e^2-s^2
  · rw [scale g hs hx]
    by_cases h : a*s ≤ t
    · rw [if_pos h,indicator_of_mem ((endpoint_iff he ha t hl hr).mpr ⟨hx,h⟩)]
      ring
    · rw [if_neg h,indicator_of_notMem
        (mt (endpoint_iff he ha t hl hr).mp (fun h' => h h'.2)),zero_mul]
  · have hn : e^2-s^2 ≠ 0 := by
      rw [show e^2-s^2 = (e-s)*(e+s) by ring]
      exact mul_ne_zero (by intro h; apply hr; linarith) (by intro h; apply hl; linarith)
    have hneg : e^2-s^2 < 0 := lt_of_le_of_ne (not_lt.mp hx) hn
    have hg0 : transverse g (e^2-s^2) = 0 := by
      have hh (z : Transverse d) : ¬ ‖z‖^2 ≤ e^2-s^2 :=
        not_le.mpr (hneg.trans_le (sq_nonneg _))
      simp [transverse,hh]
    rw [hg0,indicator_of_notMem
      (mt (endpoint_iff he ha t hl hr).mp (fun h' => hx h'.1))]
    simp

lemma built_min {f g : X → ℝ} (hf : Built A f) (hg : Built A g) :
    Built A (fun x => min (f x) (g x)) := by
  convert (hg.sub hf).cond hf hg using 1
  funext x
  split
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

lemma built_max {f g : X → ℝ} (hf : Built A f) (hg : Built A g) :
    Built A (fun x => max (f x) (g x)) := by
  convert (hg.sub hf).cond hg hf using 1
  funext x
  split
  · exact max_eq_right (by linarith)
  · exact max_eq_left (by linarith)

lemma built_endpoint (e : ℝ) {a t : X → ℝ} (ha : Built A a) (ht : Built A t) :
    Built A (fun x => endpoint e (a x) (t x)) :=
  ha.cond (built_max (.const (-e)) (built_min (.const e) (ht.div ha)))
    (ht.neg.cond (.const (-e)) (.const e))

lemma built_primitive (e : ℝ) {f : X → ℝ} (hf : Built A f) (h i : ℕ) :
    Built A (fun x => latitudePrim id e (f x) h i) := by
  induction h generalizing i with
  | zero => exact (hf.pow (i+1)).mul (.const _)
  | succ h ih => exact ((Built.const (e^2)).mul (ih i)).sub (ih (i+2))

lemma built_moment (he : 0 < e) {a t : X → ℝ} (ha : Built A a)
    (hn : ∀ x, 0 ≤ a x) (ht : Built A t) (i j : ℕ) (g : Transverse d → ℝ)
    (hg : Continuous g) (hs : ∀ (c : ℝ) z, g (c • z) = c^j * g z) :
    Built A (fun x => moment (ball d e) (axisCut d (a x)) (t x)
      (fun y => y.1^i * g y.2)) := by
  rcases Nat.even_or_odd j with ⟨k,hk⟩|hj
  · rw [← two_mul] at hk
    subst j
    have hb := built_primitive e (built_endpoint e ha ht) (d+k) i
    convert (hb.sub (.const (latitudePrim id e (-e) (d+k) i))).mul
      (.const (transverse g 1)) using 1
    funext x
    rw [even_moment he (hn x) (t x) i k hg hs,latitudePrim_eq]
  · convert (Built.const (A := A) 0) using 1
    funext x
    rw [slice he _ _ _ hg]
    simp [odd_zero g hs hj]

#print axioms built_moment
end Arnold1987.Iter.BallSlice
