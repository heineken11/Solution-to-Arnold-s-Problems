import IterBallAxis
import IterRotate

/-! Every positive odd-dimensional ball has constructible weighted cuts. -/
noncomputable section
namespace Arnold1987.Iter
theorem ball_compact (d : ℕ) {e : ℝ} (he : 0 < e) : IsCompact (ball d e) := by
  apply compact_of_box e
  · exact isClosed_le (f := fun y : Axis d => y.1^2 + ‖y.2‖^2) (by fun_prop) continuous_const
  · exact fun y hy => polySlice_bound he y hy

#print axioms ball_compact

theorem good_ball (d : ℕ) {e : ℝ} (he : 0 < e) : Good (ball d e) := by
  intro X A B t w hB ht hw
  obtain ⟨a,u,ha,hn,hu,heq⟩ := rotate_ball e B t w hB hw
  simp_rw [heq]
  exact good_ball_axis he ha hn ht hu

#print axioms good_ball
end Arnold1987.Iter
