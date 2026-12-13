import TubeOrthogonal
import TubeSides
import TubeDegree

/-! The total volume and all central cuts of the five-dimensional example. -/
noncomputable section
namespace Arnold1987.Orthogonal
open MeasureTheory Set MvPolynomial
variable {e : ℝ}

def primitive (e s : ℝ) :=
  (e^2+e^4/4)*s - ((1+e^2/2)/3)*s^3 + (1/20)*s^5

lemma primitive_deriv (e s : ℝ) :
    HasDerivAt (primitive e) (sectionDensity e s) s := by
  have h := hasDerivAt_id' s
  have h1 := h.const_mul (e^2+e^4/4)
  have h3 := (h.fun_pow 3).const_mul ((1+e^2/2)/3)
  have h5 := (h.fun_pow 5).const_mul (1/20)
  convert (h1.fun_sub h3).fun_add h5 using 1
  unfold sectionDensity
  norm_num
  ring

theorem orthogonal_closed (he : 0 < e) (he1 : e < 1)
    (v : Input) (hw : 0 < eval v W) (ha : normalA v = 0) :
    cutVolume e v = 4*Real.pi^2 *
      (primitive e (clip e (offset v)) - primitive e (-e)) := by
  have hc : Continuous (sectionDensity e) := by unfold sectionDensity; fun_prop
  rw [volume_orthogonal he he1 v hw ha]
  exact congrArg (fun z => 4*Real.pi^2*z)
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => primitive_deriv e s) (hc.intervalIntegrable _ _))

theorem total_volume (he : 0 < e) (he1 : e < 1) :
    volume.real (tube e) = 16 * Real.pi^2 * (e^3/3 + e^5/15) := by
  let v : Input := ![0,0,0,1,0,e,0]
  have hU : eval v U = 0 := by
    simp only [U,map_add,map_pow,eval_X]
    change (0:ℝ)^2 + 0^2 + 0^2 = 0
    norm_num
  have hW : eval v W = 1 := by
    simp only [W,map_add,map_pow,eval_X,hU]
    change (0:ℝ) + 1^2 + 0^2 = 1
    norm_num
  have hw : 0 < eval v W := by rw [hW]; exact one_pos
  have ha : normalA v = 0 := by simp [normalA,hU]
  have ht : offset v = e := by simp [offset,hW,show v 5 = e from rfl]
  have hs : sectionSet e v = tube e := by
    apply Set.inter_eq_left.mpr
    intro w hw
    change (Real.sqrt (sq3 w.1)-1)^2 + (w.2.1^2+w.2.2^2) ≤ e^2 at hw
    have hh := (abs_le.mp (bound2 w.2.1 e he.le
      (by linarith [sq_nonneg (Real.sqrt (sq3 w.1)-1),sq_nonneg w.2.2]))).2
    simpa [normalDot,v] using hh
  have hz := orthogonal_closed he he1 v hw ha
  rw [cutVolume,hs,ht,clip,max_eq_right (by linarith : -e ≤ e),min_self] at hz
  rw [hz,primitive,primitive]
  ring

lemma central_reduced (he : 0 < e) {a : ℝ} (ha : 0 < a) :
    reduced e a 0 = TubeDegree.total e / 2 := by
  rw [reduced,cap_exact,cap_exact]
  rcases le_total a e with h|h
  · have h1 : lower e a 0 = -a := by
      rw [lower,zero_add,max_eq_right (by linarith : -e ≤ -a),min_eq_right (by linarith)]
    have h2 : lower e (-a) 0 = a := by
      rw [lower,zero_add,neg_neg,max_eq_right (by linarith : -e ≤ a),min_eq_right h]
    rw [h1,h2]
    simp only [prim,id_eq,TubeDegree.total]
    field_simp
    ring
  · have h1 : lower e a 0 = -e := by
      rw [lower,zero_add,max_eq_left (by linarith : -a ≤ -e),min_eq_right (by linarith)]
    have h2 : lower e (-a) 0 = e := by
      rw [lower,zero_add,neg_neg,max_eq_right (by linarith : -e ≤ a),min_eq_left h]
    rw [h1,h2]
    simp only [prim,id_eq,TubeDegree.total]
    field_simp
    ring

theorem central_lower (he : 0 < e) (he1 : e < 1)
    (v : Input) (hw : 0 < eval v W) (hc : v 5 = 0) :
    cutVolume e v = volume.real (tube e)/2 := by
  have ht : offset v = 0 := by simp [offset,hc]
  have ha : 0 ≤ normalA v := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [total_volume he he1]
  rcases ha.eq_or_lt with h|h
  · rw [orthogonal_closed he he1 v hw h.symm,ht,clip,
      max_eq_right (by linarith : -e ≤ 0),min_eq_right he.le]
    unfold primitive
    ring
  · rw [volume_reduction he he1 v hw h,ht]
    exact central_reduced he h

theorem central_halves (he : 0 < e) (he1 : e < 1)
    (v : Input) (hw : 0 < eval v W) (hc : v 5 = 0) :
    cutVolume e v = volume.real (tube e)/2 ∧ upperVolume e v = volume.real (tube e)/2 := by
  rw [upper_eq_reverse]
  exact ⟨central_lower he he1 v hw hc,
    central_lower he he1 (-v) (by rwa [W_neg]) (by simp [hc])⟩

#print axioms orthogonal_closed
#print axioms total_volume
#print axioms central_halves
end Arnold1987.Orthogonal
