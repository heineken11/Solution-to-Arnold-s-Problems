import GeneralTubeLatitude
import GeneralTubeReflect

/-! Signed polynomial densities from a clipped latitude, and their rotation to
a coordinate half-ball in the auxiliary space. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric MvPolynomial
open scoped RealInnerProductSpace
variable {d : ℕ}

def clipPrim (h : ℕ) (u x : ℝ) :=
  if -u ≤ x then latitudePrim id u x h 0 - latitudePrim id u (-u) h 0 else 0

lemma latitudePrim_scaled (h : ℕ) (a r y : ℝ) (hy : -r ≤ y) :
    a^(2*h+1) * (∫ v in Icc (-r) y, (r^2-v^2)^h) =
    latitudePrim id (a*r) (a*y) h 0 - latitudePrim id (a*r) (-(a*r)) h 0 := by
  have hh := latitudePrim_eq r (-r) y h 0
  simp only [pow_zero, mul_one] at hh
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy, hh, ← mul_neg,
    latitudePrim_scale, latitudePrim_scale, Nat.add_zero, mul_sub]

theorem latitudeAll (h : ℕ) {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (x : ℝ) :
    a^(2*h+1) * (∫ v : ℝ, if |v| ≤ r ∧ a*v ≤ x then (r^2-v^2)^h else 0) =
    clipPrim h (a*r) x - clipPrim h (-a*r) x := by
  have hi : (fun v : ℝ => if |v| ≤ r ∧ a*v ≤ x then (r^2-v^2)^h else 0) =
      (Icc (-r) (min r (x/a))).indicator (fun v => (r^2-v^2)^h) := by
    funext v
    have equ : (|v| ≤ r ∧ a*v ≤ x) ↔ v ∈ Icc (-r) (min r (x/a)) := by
      rw [abs_le, mem_Icc, le_min_iff, le_div_iff₀ ha, mul_comm v a, and_assoc]
    simp only [Set.indicator, equ]
  rw [hi, integral_indicator measurableSet_Icc, neg_mul]
  simp only [clipPrim, neg_neg, latitudePrim_neg]
  by_cases hx : a*r ≤ x
  · have hl : -(a*r) ≤ x := by linarith [mul_nonneg ha.le hr]
    rw [if_pos hx, if_pos hl, min_eq_left ((le_div_iff₀ ha).2 (by linarith)),
      latitudePrim_scaled h a r r (by linarith)]
    ring
  rw [if_neg hx, sub_zero, min_eq_right ((div_le_iff₀ ha).2 (by linarith))]
  by_cases hl : -(a*r) ≤ x
  · rw [if_pos hl, latitudePrim_scaled h a r (x/a) ((le_div_iff₀ ha).2 (by linarith)),
      mul_div_cancel₀ _ ha.ne']
  rw [if_neg hl, Icc_eq_empty_of_lt ((div_lt_iff₀ ha).2 (by linarith))]
  simp

def wtAll (h : ℕ) (e a t : ℝ) (b : Transverse d) (w : ℝ × Transverse d) : ℝ :=
  if w.1^2+‖w.2‖^2 ≤ e^2 ∧ -(a*(1+w.1)) ≤ t + ⟪b,w.2⟫ then
    (1+w.1) * (latitudePrim id (a*(1+w.1)) (t+⟪b,w.2⟫) h 0 -
      latitudePrim id (a*(1+w.1)) (-(a*(1+w.1))) h 0) else 0

theorem wtAll_integrable (h : ℕ) {e : ℝ} (he : 0 < e) (a t : ℝ) (b : Transverse d) :
    Integrable (wtAll h e a t b) := by
  apply ind_integrable (fun w : ℝ × Transverse d =>
      w.1^2+‖w.2‖^2 ≤ e^2 ∧ -(a*(1+w.1)) ≤ t + ⟪b,w.2⟫)
    (fun w => (1+w.1) * (latitudePrim id (a*(1+w.1)) (t+⟪b,w.2⟫) h 0 -
      latitudePrim id (a*(1+w.1)) (-(a*(1+w.1))) h 0)) e
  · rw [Set.setOf_and]
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact fun w h => polySlice_bound he w h.1
  apply Continuous.mul (by fun_prop)
  apply Continuous.sub <;> apply latitudePrim_cont <;> fun_prop

theorem wtAll_tilt (h : ℕ) (e a t : ℝ) (b : Transverse d) (hu : a^2+‖b‖^2=1) :
    (∫ w, wtAll h e a t b w) = ∫ w, polySlice (polyAll h) e a t b w := by
  rw [integral_reflectD a b hu (wtAll h e a t b)]
  apply integral_congr_ae
  filter_upwards with w
  have hx := reflect_first a b hu w.1 w.2
  have ht : t + ⟪b,w.2 + ((w.1-(a*w.1+⟪b,w.2⟫))/(1-a)) • b⟫ =
      t+w.1-a*(a*w.1+⟪b,w.2⟫) := by linarith
  have hl : -(a*(1+(a*w.1+⟪b,w.2⟫))) ≤ t+w.1-a*(a*w.1+⟪b,w.2⟫) ↔ -(t+a) ≤ w.1 :=
    by constructor <;> intro hy <;> linarith
  simp only [wtAll, reflect_square a b hu, ht, hl, polySlice, polyAll, map_mul, map_add,
    map_sub, map_neg, map_one, eval_latitudePrim, eval_X]
  rfl

#print axioms latitudeAll
#print axioms wtAll_tilt
end Arnold1987
