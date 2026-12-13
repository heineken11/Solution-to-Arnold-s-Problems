import GeneralTubeLatitude

/-!
# Nonvanishing of the two polynomial caps in every dimension
At a = 0 the latitude radius is zero. After multiplying by (-1)^h,
the cap density has one sign and is positive on an open subset.
-/
noncomputable section
namespace Arnold1987.AllDims
open MeasureTheory Set Metric MvPolynomial
open scoped RealInnerProductSpace
variable {d : ℕ} {e : ℝ}

lemma radialFactor_pos (h : ℕ) : 0 < radialFactor h := by
  refine mul_pos ?_ (by positivity)
  exact ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne'
    measure_closedBall_lt_top.ne

lemma latitude_at_zero (x : ℝ) (h k : ℕ) :
    (-1)^h * latitudePrim id 0 x h k =
      x^(2*h+k+1) * (2*(h:ℝ)+k+1)⁻¹ := by
  induction h generalizing k with
  | zero => simp [latitudePrim]
  | succ h ih =>
    rw [latitudePrim,pow_succ,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_sub,
      mul_neg,mul_neg_one,neg_mul,neg_neg,ih]
    rw [show 2*(h+1)+k+1 = 2*h+(k+2)+1 by omega]
    push_cast
    ring

lemma eval_zero (h : ℕ) (s z t : ℝ) :
    (-1)^h * eval (poly4arg 0 t s z) (polyAll h) =
      (1+z) * ((t+s)^(2*h+1) * (2*(h:ℝ)+1)⁻¹) := by
  simp only [polyAll,map_mul,map_add,map_one,map_sub,eval_latitudePrim,map_neg,eval_X]
  change (-1:ℝ)^h * ((1+(0*s+z)) * (latitudePrim id (0*(1+(0*s+z))) (t+s-0*(0*s+z)) h 0 -
    latitudePrim id (0*(1+(0*s+z))) (-(0*(1+(0*s+z)))) h 0)) = _
  rw [mul_left_comm,mul_sub]
  simp [latitude_at_zero]

lemma cap_weight {b : Transverse d} (hb : ‖b‖ = 1) (he : 0 < e) (he1 : e < 1)
    {w : ℝ × Transverse d} (hw : w.1^2 + ‖w.2‖^2 ≤ e^2) :
    0 < 1 + ⟪b,w.2⟫ := by
  have hw' : ‖w.2‖ ≤ e := le_of_sq_le_sq (by linarith [sq_nonneg w.1]) he.le
  have h := abs_real_inner_le_norm b w.2
  rw [hb,one_mul] at h
  linarith [(abs_le.mp h).1]

lemma cap_nonzero (h : ℕ) (he : 0 < e) (he1 : e < 1)
    (b : Transverse d) (hb : ‖b‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    radialFactor h * (∫ y, polySlice (polyAll h) e 0 t b y) ≠ 0 := by
  let f := fun y => (-1:ℝ)^h * polySlice (polyAll h) e 0 t b y
  have hf : 0 ≤ f := by
    intro w
    change 0 ≤ (-1:ℝ)^h * polySlice (polyAll h) e 0 t b w
    unfold polySlice
    split
    · next hw =>
      rw [eval_zero]
      have hp := cap_weight hb he he1 hw.1
      have ht' : 0 ≤ t+w.1 := by linarith [hw.2]
      positivity
    · simp
  let U := {w : ℝ × Transverse d | w.1^2 + ‖w.2‖^2 < e^2 ∧ -(t+0) < w.1}
  have ho : IsOpen U :=
    (isOpen_lt (f := fun w : ℝ × Transverse d => w.1^2 + ‖w.2‖^2)
      (by fun_prop) continuous_const).inter (isOpen_lt continuous_const continuous_fst)
  have hu : U.Nonempty := by
    refine ⟨(e/2,0),?_⟩
    change (e/2)^2 + ‖(0:Transverse d)‖^2 < e^2 ∧ -(t+0) < e/2
    rw [norm_zero]
    constructor <;> nlinarith
  have hs : U ⊆ Function.support f := by
    intro w hw
    have hh : w.1^2 + ‖w.2‖^2 ≤ e^2 ∧ -(t+0) ≤ w.1 := ⟨hw.1.le,hw.2.le⟩
    change (-1:ℝ)^h * polySlice (polyAll h) e 0 t b w ≠ 0
    rw [polySlice,if_pos hh,eval_zero]
    have hp := cap_weight hb he he1 hh.1
    have ht' : 0 < t+w.1 := by linarith [hw.2]
    positivity
  have hi : Integrable f := (polySlice_integrable _ he 0 t b).const_mul _
  have hp := (integral_pos_iff_support_of_nonneg hf hi).mpr
    ((ho.measure_pos volume hu).trans_le (measure_mono hs))
  unfold f at hp
  rw [integral_const_mul] at hp
  exact mul_ne_zero (radialFactor_pos h).ne' (right_ne_zero_of_mul hp.ne')

theorem cap_zero_ne (h : ℕ) (he : 0 < e) (he1 : e < 1) (b : Transverse d) (hb : ‖b‖ = 1) :
    radialFactor h * (∫ y, polySlice (polyAll h) e 0 0 b y) ≠ 0 :=
  cap_nonzero h he he1 b hb le_rfl

theorem cap_e_ne (h : ℕ) (he : 0 < e) (he1 : e < 1) (b : Transverse d) (hb : ‖b‖ = 1) :
    radialFactor h * (∫ y, polySlice (polyAll h) e 0 e b y) ≠ 0 :=
  cap_nonzero h he he1 b hb he.le

#print axioms cap_zero_ne
#print axioms cap_e_ne
end Arnold1987.AllDims
