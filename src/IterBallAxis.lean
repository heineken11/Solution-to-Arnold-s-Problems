import IterBallSlice
import IterWeights

/-! Axial moments of odd-dimensional balls with arbitrary polynomial weight. -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory
open scoped Classical
variable {d : ℕ} {e : ℝ} {X : Type} {A : (X → ℝ) → Prop}

theorem good_ball_axis (he : 0 < e) {a t : X → ℝ} (ha : Built A a)
    (hn : ∀ x, 0 ≤ a x) (ht : Built A t) {w : X → Axis d → ℝ} (hw : Weight A (Axis d) w) :
    Built A (fun x => moment (ball d e) (axisCut d (a x)) (t x) (w x)) := by
  apply hw.axis_cases
    (fun u => Built A (fun x => moment (ball d e) (axisCut d (a x)) (t x) (u x)))
  · intro f g hf hg h1 h2
    convert h1.add h2 using 1
    funext x
    unfold moment
    rw [← integral_add (BallSlice.integrable he _ _ (hf.cont x))
      (BallSlice.integrable he _ _ (hg.cont x))]
    apply integral_congr_ae
    filter_upwards with z
    split <;> simp
  · intro i j g U hg hs hU
    convert (BallSlice.built_moment he ha hn ht i j g hg hs).mul hU using 1
    funext x
    unfold moment
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    split <;> simp

#print axioms good_ball_axis
end Arnold1987.Iter
