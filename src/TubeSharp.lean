import TubeAnswer
noncomputable section
namespace Arnold1987
open Set MvPolynomial

/-- The support values are attained, including for a normal orthogonal to the core. -/
private lemma unitDir (p q r A : ℝ) (hA : A^2 = p^2 + q^2 + r^2) :
    ∃ (x y z : ℝ), x^2+y^2+z^2=1 ∧ p*x+q*y+r*z = A := by
  by_cases ha : A = 0
  · have hp : p = 0 := by nlinarith [sq_nonneg q, sq_nonneg r]
    exact ⟨1,0,0,by norm_num, by simp [hp,ha]⟩
  exact ⟨p/A, q/A, r/A, by field_simp; linarith, by field_simp; linarith⟩

private lemma supportPoint (v : Input) (hw : 0 < eval v W) {d : ℝ} (hd : 0 < d) :
    ∃ w ∈ tube d, normalDot v w.1 w.2 = Real.sqrt (eval v U) + d*Real.sqrt (eval v W) := by
  let A := Real.sqrt (eval v U)
  let N := Real.sqrt (eval v W)
  have hn : 0 < N := Real.sqrt_pos.mpr hw
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hA : A^2 = eval v U := Real.sq_sqrt (by rw [eval_U]; positivity)
  have hN : A^2 + v 3^2 + v 4^2 = N^2 := by rw [hA, ← eval_W, Real.sq_sqrt hw.le]
  obtain ⟨x,y,z,hu,hp⟩ := unitDir (v 0) (v 1) (v 2) A (hA.trans (eval_U v))
  let s := d/N
  let r := 1+s*A
  have hr : 0 < r := by unfold r s; positivity
  refine ⟨((r*x,r*y,r*z),s*v 3,s*v 4), ?_, ?_⟩
  · change (Real.sqrt ((r*x)^2 + (r*y)^2 + (r*z)^2) - 1)^2 +
      ((s*v 3)^2 + (s*v 4)^2) ≤ d^2
    rw [show (r*x)^2 + (r*y)^2 + (r*z)^2 = r^2 by linear_combination r^2 * hu,
      Real.sqrt_sq hr.le]
    apply le_of_eq
    dsimp only [r, s]
    field_simp
    linear_combination d^2 * hN
  · change (v 0*(r*x)+v 1*(r*y)+v 2*(r*z)) + (v 3*(s*v 3)+v 4*(s*v 4)) = A+d*N
    rw [show v 0*(r*x)+v 1*(r*y)+v 2*(r*z) = r*A by linear_combination r*hp]
    dsimp only [r, s]
    field_simp
    linear_combination d * hN

theorem crossing_iff {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (v : Input) (hw : 0 < eval v W) :
    Crosses e v ↔ -(e+normalA v) < offset v ∧ offset v < e+normalA v := by
  refine ⟨crossing_offset he he1 v hw, ?_⟩
  intro ht
  have hh : max 0 (|offset v| - normalA v) < e :=
    max_lt he (by linarith [abs_lt.mpr ht])
  obtain ⟨d,h0,hd⟩ := exists_between hh
  have hd0 := lt_of_le_of_lt (le_max_left _ _) h0
  obtain ⟨w, hw₁, hw₂⟩ := supportPoint v hw hd0
  let F : D5 → ℝ := fun x => normalDot v x.1 x.2
  have hf : Continuous F := by unfold F normalDot; fun_prop
  have hneg : -w ∈ tube d := by
    simpa [tube, tubeFn, sq3, sq2] using hw₁
  have hwneg : F (-w) = -F w := by simp [F,normalDot]; ring
  have hbound : |v 5| < F w := by
    change |v 5| < normalDot v w.1 w.2
    have H := lt_of_le_of_lt (le_max_right _ _) h0
    rw [hw₂]
    have hn := Real.sqrt_pos.mpr hw
    rw [offset, abs_div, abs_of_pos hn, normalA, ← sub_div, div_lt_iff₀ hn] at H
    linarith
  have hp := (tube_path hd0 (hd.trans he1)).isConnected.isPreconnected
  obtain ⟨u,hu,hu'⟩ := hp.intermediate_value hneg hw₁ hf.continuousOn
    (show v 5 ∈ Icc (F (-w)) (F w) by rw [hwneg]; exact abs_le.mp hbound.le)
  exact ⟨u, (tube_interior_iff he he1 u).mpr
    (lt_of_le_of_lt (show tubeFn u.1 u.2 ≤ d^2 from hu) (by nlinarith)), hu'⟩

/-- The lower bound already follows by considering the lower half-space alone. -/
theorem actual_lower12 {e : ℝ} (he : 0 < e) (he1 : e < 1) (Q : Raw) (hq : Q ≠ 0)
    (h : ∀ v : Input, 0 < eval v W → Crosses e v →
      eval (withValue v (cutVolume e v)) Q = 0) : 12 ≤ degreeOf 6 Q := by
  apply TubeDegree.lower12 e he he1 Q hq
  intro v hw ha ht
  rw [← volume_reduction he he1 v hw ha]
  exact h v hw ((crossing_iff he he1 v hw).mpr ht)

/-- The analogous lower bound allowing arbitrary hyperplanes. -/
theorem actual_lower14 {e : ℝ} (he : 0 < e) (he1 : e < 1) (Q : Raw) (hq : Q ≠ 0)
    (h : ∀ v : Input, 0 < eval v W →
      eval (withValue v (cutVolume e v)) Q = 0) : 14 ≤ degreeOf 6 Q := by
  apply TubeDegree.lower14 e he he1 Q hq
  intro v hw ha
  rw [← volume_reduction he he1 v hw ha]
  exact h v hw

/-- Volume degrees of nonzero polynomials that work on both sides of each allowed cut. -/
def cutDegrees (e : ℝ) (allowed : Input → Prop) : Set ℕ :=
  {n | ∃ Q : Raw, Q ≠ 0 ∧ degreeOf 6 Q = n ∧
    ∀ v : Input, 0 < eval v W → allowed v →
      ∀ z, (z = cutVolume e v ∨ z = upperVolume e v) → eval (withValue v z) Q = 0}

theorem sharp12 {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    IsLeast (cutDegrees e (Crosses e)) 12 := by
  have H (Q : Raw) (hq : Q ≠ 0)
      (h : ∀ v : Input, 0 < eval v W → Crosses e v →
       ∀ z, (z = cutVolume e v ∨ z = upperVolume e v) → eval (withValue v z) Q = 0) :
      12 ≤ degreeOf 6 Q :=
    actual_lower12 he he1 Q hq (fun v hw hc => h v hw hc _ (Or.inl rfl))
  obtain ⟨Q,hq,hd,h⟩ := actual_degree12 he he1
  refine ⟨⟨Q,hq,hd.antisymm (H Q hq h),h⟩, ?_⟩
  rintro n ⟨P,hp,rfl,hP⟩
  exact H P hp hP

theorem sharp14 {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    IsLeast (cutDegrees e (fun _ => True)) 14 := by
  obtain ⟨Q,hq,hd,h⟩ := actual_degree14 he he1
  have hl := actual_lower14 he he1 Q hq (fun v hw => h v hw _ (Or.inl rfl))
  refine ⟨⟨Q,hq,hd.antisymm hl,fun v hw _ => h v hw⟩, ?_⟩
  rintro n ⟨P,hp,rfl,hP⟩
  exact actual_lower14 he he1 P hp (fun v hw => hP v hw trivial _ (Or.inl rfl))

#print axioms crossing_iff
#print axioms actual_lower12
#print axioms actual_lower14
#print axioms sharp12
#print axioms sharp14

end Arnold1987
