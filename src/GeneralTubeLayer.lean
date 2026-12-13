import GeneralTubeWeights

/-! Fubini reduction in the odd-dimensional block of the tube. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {d : ℕ}

lemma radial_norm_bound (x : ℝ × Transverse d) (R : ℝ) (hr : 0 ≤ R)
    (h : Real.sqrt (x.1^2+‖x.2‖^2) ≤ R) : ‖x‖ ≤ R := by
  have hh : x.1^2+‖x.2‖^2 ≤ R^2 := (Real.sqrt_le_iff.mp h).2
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (bound2 _ _ hr (by linarith [sq_nonneg ‖x.2‖]))
    (le_of_sq_le_sq (by linarith [sq_nonneg x.1]) hr)

def layerAll (h : ℕ) (e a d c : ℝ) (w : D2) : ℝ :=
  if |w.1| ≤ w.2 ∧ (w.2-1)^2+c ≤ e^2 ∧ a*w.1 ≤ d then
    radialFactor h * w.2 * (w.2^2-w.1^2)^h else 0

def fiberAll (h : ℕ) (e a d c : ℝ) (x : ℝ × Transverse (h+1)) : ℝ :=
  if (Real.sqrt (x.1^2+‖x.2‖^2)-1)^2+c ≤ e^2 ∧ a*x.1 ≤ d then (1:ℝ) else 0

lemma layerAll_integrable (h : ℕ) {e : ℝ} (he : 0 < e) (a d c : ℝ) (hc : 0 ≤ c) :
    Integrable (layerAll h e a d c) := by
  apply ind_integrable (fun w : D2 => |w.1| ≤ w.2 ∧ (w.2-1)^2+c ≤ e^2 ∧ a*w.1 ≤ d)
    (fun w => radialFactor h * w.2 * (w.2^2-w.1^2)^h) (1+e)
  · simp only [Set.setOf_and]
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) (by fun_prop)
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
  · rintro w ⟨hv,hr,_⟩
    have hu := bound2 (w.2-1) e he.le (by linarith)
    have hw := (abs_le.mp hu).2
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (by linarith) (by rw [abs_of_nonneg (le_trans (abs_nonneg _) hv)]; linarith)
  · fun_prop

lemma fiberAll_integrable (h : ℕ) {e : ℝ} (he : 0 < e) (a d c : ℝ) (hc : 0 ≤ c) :
    Integrable (fiberAll h e a d c) := by
  apply ind_integrable (fun x : ℝ × Transverse (h+1) =>
    (Real.sqrt (x.1^2+‖x.2‖^2)-1)^2+c ≤ e^2 ∧ a*x.1 ≤ d) (fun _ => 1) (1+e)
  · rw [Set.setOf_and]
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
  · intro x hx
    have ht := (abs_le.mp (bound2 (Real.sqrt (x.1^2+‖x.2‖^2)-1) e he.le
      (by linarith [hx.1]))).2
    exact radial_norm_bound x _ (by linarith) (by linarith)
  · exact continuous_const

lemma layer_to_weightAll (h : ℕ) {e a : ℝ} (he : 0 < e) (he1 : e < 1) (ha : 0 < a)
    (b : Transverse d) (t : ℝ) (y : Transverse d) (w : ℝ) :
    a^(2*h+1) * (∫ v : ℝ, layerAll h e a (t+⟪b,y⟫) (‖y‖^2) (v,1+w)) =
      radialFactor h * (wtAll h e a t b (w,y) - wtAll h e (-a) t b (w,y)) := by
  have hh : 1+w-1=w := by ring
  by_cases hw : w^2 + ‖y‖^2 ≤ e^2
  · have hr : 0 ≤ 1+w := by
      have hh' := (abs_le.mp (bound2 w e he.le (by linarith [sq_nonneg ‖y‖]))).1
      linarith
    have hx := latitudeAll h hr ha (t+⟪b,y⟫)
    unfold clipPrim at hx
    simp only [layerAll, hh, hw, true_and, wtAll]
    simp_rw [← mul_ite_zero]
    rw [integral_const_mul, mul_left_comm, hx]
    ring
  · simp [layerAll, hh, hw, wtAll]

lemma fiber_to_layerAll (h : ℕ) (e a d c v : ℝ) :
    (∫ z : Transverse (h+1), fiberAll h e a d c (v,z)) =
      ∫ r : ℝ, layerAll h e a d c (v,r) := by
  let f (r : ℝ) := if (r-1)^2+c ≤ e^2 ∧ a*v ≤ d then (1:ℝ) else 0
  have hf : Measurable f := by
    apply Measurable.ite _ measurable_const measurable_const
    rw [Set.setOf_and]
    apply MeasurableSet.inter
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact MeasurableSet.const _
  refine (radialAll h v f hf).trans ?_
  apply integral_congr_ae
  filter_upwards with r
  simp only [f, layerAll]
  split_ifs <;> simp_all

lemma fiber_to_weightAll (h : ℕ) {e a : ℝ} (he : 0 < e) (he1 : e < 1) (ha : 0 < a)
    (b : Transverse d) (t : ℝ) (y : Transverse d) :
    a^(2*h+1) * (∫ x, fiberAll h e a (t+⟪b,y⟫) (‖y‖^2) x) =
    ∫ w : ℝ, radialFactor h * (wtAll h e a t b (w,y) - wtAll h e (-a) t b (w,y)) := by
  let x := t+⟪b,y⟫
  let c := ‖y‖^2
  have hi := layerAll_integrable h he a x c (sq_nonneg _)
  have heq : (∫ z, fiberAll h e a x c z) = ∫ w : ℝ, ∫ v : ℝ, layerAll h e a x c (v,1+w) := by
    calc
      _ = ∫ v : ℝ, ∫ z : Transverse (h+1), fiberAll h e a x c (v,z) :=
        integral_prod _ (fiberAll_integrable h he a x c (sq_nonneg _))
      _ = ∫ v : ℝ, ∫ r : ℝ, layerAll h e a x c (v,r) :=
        integral_congr_ae (Filter.Eventually.of_forall (fiber_to_layerAll h e a x c))
      _ = ∫ r : ℝ, ∫ v : ℝ, layerAll h e a x c (v,r) :=
        (integral_prod (layerAll h e a x c) hi).symm.trans (integral_prod_symm _ hi)
      _ = _ := (integral_add_left_eq_self
        (fun r : ℝ => ∫ v : ℝ, layerAll h e a x c (v,r)) 1).symm
  rw [heq, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (layer_to_weightAll h he he1 ha b t y))

#print axioms fiber_to_weightAll
end Arnold1987
