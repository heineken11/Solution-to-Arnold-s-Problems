import GeneralTubeGeometry
import Mathlib.Analysis.Analytic.Constructions
import TubeGeometry
import TubeSides
import TubeDegree

/-! # Arnold 1987–14 in five dimensions
The theorem connects the geometric boundary and both actual half-space volumes
to a single nonzero polynomial in the raw coefficients and volume. -/
noncomputable section
namespace Arnold1987
open MeasureTheory MvPolynomial Set

/-- A direct witness to the existence question. -/
theorem arnold_1987_14 : ∃ e : ℝ, 0 < e ∧ e < 1 ∧ TubeGeometry e ∧ AlgebraicCuts e :=
  ⟨1/2, by norm_num, by norm_num, tube_geometry (by norm_num) (by norm_num),
    both_sides (by norm_num) (by norm_num)⟩

/-- Points in the topological interior satisfy the strict tube inequality. -/
theorem tube_interior_iff {e : ℝ} (he : 0 < e) (he1 : e < 1) (w : D5) :
    w ∈ interior (tube e) ↔ tubeFn w.1 w.2 < e^2 := by
  constructor
  · intro h
    have hh : w ∈ tube e := interior_subset h
    apply lt_of_le_of_ne hh
    intro heq
    have hb := (mem_tube_boundary he he1 w).mpr heq
    exact hb.2 h
  · intro h
    let s : Set D5 := {w | tubeFn w.1 w.2 < e^2}
    have hs : IsOpen s := by unfold s tubeFn sq3 sq2; exact isOpen_lt (by fun_prop) continuous_const
    have ht : s ⊆ tube e := by intro x h; exact (show tubeFn x.1 x.2 < e^2 from h).le
    exact interior_maximal ht hs h

/-- Hyperplanes meeting the topological interior. -/
def Crosses (e : ℝ) (v : Input) : Prop :=
  ∃ w ∈ interior (tube e), normalDot v w.1 w.2 = v 5

private lemma cs3 (p q r x y z : ℝ) :
    |p*x+q*y+r*z| ≤ Real.sqrt (p^2+q^2+r^2) * Real.sqrt (x^2+y^2+z^2) := by
  apply bound2 _ _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have he : (p^2+q^2+r^2)*(x^2+y^2+z^2) - (p*x+q*y+r*z)^2 =
      (p*y-q*x)^2 + (p*z-r*x)^2 + (q*z-r*y)^2 := by ring
  exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ (p*y-q*x)^2 + (p*z-r*x)^2 + (q*z-r*y)^2))

private lemma bound_plane (e A N r u v y z d c : ℝ) (he : 0 < e)
    (hn : 0 < N) (hn' : A^2+u^2+v^2 = N^2)
    (hs : |d| ≤ A*r) (ht : (r-1)^2+(y^2+z^2) < e^2)
    (heq : d + (u*y+v*z) = c) : |c/N| < e + A/N := by
  have ht' : Real.sqrt ((r-1)^2+y^2+z^2) < e := by
    rw [Real.sqrt_lt' he, add_assoc]
    exact ht
  have hz := cs3 A u v (r-1) y z
  have hy := cs3 (-A) u v (r-1) y z
  rw [hn', Real.sqrt_sq hn.le] at hz
  rw [neg_sq, hn', Real.sqrt_sq hn.le, neg_mul] at hy
  have hz' := (abs_lt.mp (hz.trans_lt (mul_lt_mul_of_pos_left ht' hn))).2
  have hy' := (abs_lt.mp (hy.trans_lt (mul_lt_mul_of_pos_left ht' hn))).1
  rw [abs_div, abs_of_pos hn, div_lt_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne', abs_lt]
  constructor
  · linarith only [(abs_le.mp hs).1,hy', heq]
  · linarith only [(abs_le.mp hs).2,hz', heq]

lemma eval_U (v : Input) : eval v U = v 0^2+v 1^2+v 2^2 := by simp [U]

lemma eval_W (v : Input) : eval v W = eval v U + v 3^2 + v 4^2 := by simp [W]

private theorem crossing_core {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (v : Input) (h : Crosses e v) (A N : ℝ) (ha : A = v 0^2+v 1^2+v 2^2)
    (hn : N = A + v 3^2 + v 4^2) (hw : 0 < N) :
    -(e+Real.sqrt A / Real.sqrt N) < v 5 / Real.sqrt N ∧
    v 5 / Real.sqrt N < e + Real.sqrt A / Real.sqrt N := by
  obtain ⟨w,hx,heq⟩ := h
  let x := w.1
  let y := w.2
  unfold normalDot at heq
  have hh : tubeFn x y < e^2 := (tube_interior_iff he he1 w).mp hx
  have hA : 0 ≤ A := by rw [ha]; positivity
  have hb : (Real.sqrt A)^2+v 3^2+v 4^2 = (Real.sqrt N)^2 :=
    by rw [Real.sq_sqrt hA,Real.sq_sqrt hw.le,hn]
  have hc : |v 0*x.1 + v 1*x.2.1 + v 2*x.2.2| ≤ Real.sqrt A * Real.sqrt (sq3 x) := by
    rw [ha]
    unfold sq3
    exact cs3 (v 0) (v 1) (v 2) x.1 x.2.1 x.2.2
  apply abs_lt.mp
  exact (bound_plane e (Real.sqrt A) (Real.sqrt N)
    (Real.sqrt (sq3 x)) (v 3) (v 4) y.1 y.2
    (v 0*x.1 + v 1*x.2.1 + v 2*x.2.2) (v 5) he (Real.sqrt_pos.mpr hw)
      hb hc hh heq)

theorem crossing_offset {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (v : Input) (hw : 0 < eval v W) (h : Crosses e v) :
    -(e+normalA v) < offset v ∧ offset v < e+normalA v :=
  crossing_core he he1 v h (eval v U) (eval v W) (eval_U v) (eval_W v) hw

private lemma signs {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (v : Input) (hw : 0 < eval v W) (z : ℝ)
    (hz : z = cutVolume e v ∨ z = upperVolume e v) :
    ∃ t : ℝ, fits (withValue v z) (normalA v) t ∧
      (0 < normalA v → z = reduced e (normalA v) t) ∧ |t| = |offset v| := by
  obtain ⟨hw', ha', ht'⟩ := same_coefficients v z
  have hf : fits (withValue v z) (normalA v) (offset v) := by
    rw [← ha', ← ht']
    exact normalized_fits _ (hw'.symm ▸ hw)
  rcases hz with rfl|rfl
  · exact ⟨_, hf, volume_reduction he he1 v hw, rfl⟩
  · exact ⟨-offset v, by simpa only [fits, neg_sq] using hf,
      upper_reduction he he1 v hw, abs_neg _⟩

theorem actual_degree14 {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ∃ Q : Raw, Q ≠ 0 ∧ degreeOf 6 Q ≤ 14 ∧
    ∀ v : Input, 0 < eval v W → ∀ z, (z = cutVolume e v ∨ z = upperVolume e v) →
      eval (withValue v z) Q = 0 := by
  obtain ⟨Q,hQ,hdeg,H⟩ := TubeDegree.full_rel e he
  refine ⟨Q,hQ,hdeg,?_⟩
  intro v hw z hz
  obtain ⟨t,hf,hr,_⟩ := signs he he1 v hw z hz
  exact H _ _ _ hf (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hr

theorem actual_degree12 {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ∃ Q : Raw, Q ≠ 0 ∧ degreeOf 6 Q ≤ 12 ∧
    ∀ v : Input, 0 < eval v W → Crosses e v →
    ∀ z, (z = cutVolume e v ∨ z = upperVolume e v) → eval (withValue v z) Q = 0 := by
  obtain ⟨Q,hQ,hdeg,H⟩ := TubeDegree.inside_rel e he
  refine ⟨Q,hQ,hdeg,?_⟩
  intro v hw hc z hz
  obtain ⟨t,hf,hr,ht⟩ := signs he he1 v hw z hz
  apply H _ _ _ hf (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hr
  intro _
  rw [← abs_lt, ht]
  exact abs_lt.mpr (crossing_offset he he1 v hw hc)

#print axioms arnold_1987_14
#print axioms actual_degree14
#print axioms actual_degree12
end Arnold1987

namespace Arnold1987
/-- The two antipodal points on the center sphere have their midpoint outside. -/
theorem tube_nonconvex {e : ℝ} (he : 0 < e) (he1 : e < 1) : ¬ Convex ℝ (tube e) := by
  let p : D5 := ((1,0,0),0,0)
  have hp : p ∈ tube e := by
    norm_num [p,tube,tubeFn,sq3,sq2]
    all_goals exact sq_nonneg e
  have hn : -p ∈ tube e := by
    norm_num [p,tube,tubeFn,sq3,sq2]
    all_goals exact sq_nonneg e
  intro hc
  have h := hc hp hn (a := (1:ℝ)/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_neg,add_neg_cancel] at h
  norm_num [tube,tubeFn,sq3,sq2] at h
  nlinarith [abs_of_pos he]

theorem tubeQuartic_analytic (e : ℝ) (w : D5) : AnalyticAt ℝ (tubeQuartic e) w := by
  unfold tubeQuartic sq3 sq2
  have h1 : AnalyticAt ℝ (fun w : D5 => w.1) w := analyticAt_fst
  have h2 : AnalyticAt ℝ (fun w : D5 => w.2) w := analyticAt_snd
  have a : AnalyticAt ℝ (fun w : D5 => w.1.1) w := analyticAt_fst.comp h1
  have b : AnalyticAt ℝ (fun w : D5 => w.1.2) w := analyticAt_snd.comp h1
  have c : AnalyticAt ℝ (fun w : D5 => w.1.2.1) w := analyticAt_fst.comp b
  have d : AnalyticAt ℝ (fun w : D5 => w.1.2.2) w := analyticAt_snd.comp b
  have f : AnalyticAt ℝ (fun w : D5 => w.2.1) w := analyticAt_fst.comp h2
  have g : AnalyticAt ℝ (fun w : D5 => w.2.2) w := analyticAt_snd.comp h2
  have h3 := ((a.fun_pow 2).fun_add (c.fun_pow 2)).fun_add (d.fun_pow 2)
  have h4 := (f.fun_pow 2).fun_add (g.fun_pow 2)
  have u := ((h3.fun_add h4).fun_add (analyticAt_const (v:=(1:ℝ)))).fun_sub (analyticAt_const (v:=e^2))
  exact (u.fun_pow 2).fun_sub ((analyticAt_const (v:=(4:ℝ))).fun_mul h3)

theorem all_nonconvex (h d : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ¬ Convex ℝ (tubeAll h d e) := by
  let p : XY h d := ((1,0),0)
  have hp : p ∈ tubeAll h d e := by
    norm_num [p,tubeAll]
    all_goals exact sq_nonneg e
  have hn : -p ∈ tubeAll h d e := by
    norm_num [p,tubeAll]
    all_goals exact sq_nonneg e
  intro hc
  have h0 := hc hp hn (a := (1:ℝ)/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_neg,add_neg_cancel] at h0
  norm_num [tubeAll] at h0
  nlinarith [abs_of_pos he]
end Arnold1987
