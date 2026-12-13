import IterReorder
import IterCompact

/-! Reduction of a homogeneous weighted moment to the generating cross section. -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory Set RadialEven
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]

private def radialTest (i : ℕ) (R : ℝ) (K : Set (ℝ × E))
    (a : ℝ) (B : E →ₗ[ℝ] ℝ) (t : ℝ) (U : E → ℝ) (y : E) (v r : ℝ) : ℝ :=
  if (r-R,y) ∈ K ∧ a*v + B y ≤ t then v^i * U y else 0

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] in
private lemma radialTest_measurable (i : ℕ) (R : ℝ) (K : Set (ℝ × E)) (hk : IsCompact K)
    (a : ℝ) (B : E →ₗ[ℝ] ℝ) (t : ℝ) (U : E → ℝ) (y : E) (v : ℝ) :
    Measurable (radialTest i R K a B t U y v) := by
  unfold radialTest
  by_cases hv : a*v + B y ≤ t
  · have hh : IsClosed {r : ℝ | (r-R,y) ∈ K} :=
      hk.isClosed.preimage (f := fun r => (r-R,y)) (by fun_prop)
    simp only [hv, and_true]
    exact Measurable.ite hh.measurableSet measurable_const measurable_const
  · simp [hv]

private theorem piece_reorder (h i : ℕ) (g : Transverse (h+1) → ℝ) (hg : Continuous g)
    (R : ℝ) (K : Set (ℝ × E)) (hk : IsCompact K)
    (a : ℝ) (B : E →ₗ[ℝ] ℝ) (t : ℝ) (U : E → ℝ) (hU : Continuous U) :
    moment (lift h R K) (straight (h+1) a B) t (piece i g (fun _ : Unit => U) ()) =
      ∫ y : E, ∫ v : ℝ, ∫ z : Transverse (h+1),
        g z * radialTest i R K a B t U y v (rad v z) := by
  let W := piece i g (fun _ : Unit => U) ()
  have hw : Continuous W := by unfold W piece; fun_prop
  let F := fun w : Axis (h+1) × E =>
    if w ∈ lift h R K ∧ straight (h+1) a B w ≤ t then W w else 0
  have hf : Integrable F ((volume : Measure (Axis (h+1))).prod volume) :=
    moment_integrable (lift_compact h R hk) (straight (h+1) a B) t hw
  change (∫ w, F w ∂(volume : Measure (Axis (h+1))).prod volume) = _
  rw [integral_prod_symm F hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae] with y hy
  rw [Measure.volume_eq_prod ℝ (Transverse (h+1)), integral_prod _ hy]
  apply integral_congr_ae
  filter_upwards with v
  apply integral_congr_ae
  filter_upwards with z
  have hB : straight (h+1) a B ((v,z),y) = a*v + B y := rfl
  simp only [F,hB,lift,mem_setOf_eq,W,piece,radialTest]
  split <;> ring

theorem piece_odd (h i j : ℕ) (g : Transverse (h+1) → ℝ) (hg : Continuous g)
    (hs : ∀ (c : ℝ) z, g (c • z) = c^(2*j+1) * g z)
    (R : ℝ) (K : Set (ℝ × E)) (hk : IsCompact K)
    (a : ℝ) (B : E →ₗ[ℝ] ℝ) (t : ℝ) (U : E → ℝ) (hU : Continuous U) :
    moment (lift h R K) (straight (h+1) a B) t (piece i g (fun _ : Unit => U) ()) = 0 := by
  rw [piece_reorder h i g hg R K hk a B t U hU]
  have hneg (z : Transverse (h+1)) : g (-z) = -g z := by
    simpa [pow_succ,pow_mul] using hs (-1) z
  have hz (v : ℝ) (f : ℝ → ℝ) : (∫ z, g z * f (rad v z)) = 0 := by
    let G := fun z => g z * f (rad v z)
    have hh : (∫ z, G z) = -(∫ z, G z) := by
      rw [← integral_neg, ← integral_neg_eq_self G volume]
      apply integral_congr_ae
      filter_upwards with z
      simp only [G, rad, norm_neg, hneg, neg_mul]
    change (∫ z, G z) = 0
    linarith
  simp only [hz,integral_zero]

theorem piece_even (h i j : ℕ) (g : Transverse (h+1) → ℝ) (hg : Continuous g)
    (hs : ∀ (c : ℝ) z, g (c • z) = c^(2*j) * g z) :
    ∃ k : ℝ, ∀ (R : ℝ) (K : Set (ℝ × E)), IsCompact K →
    ∀ (a : ℝ) (B : E →ₗ[ℝ] ℝ) (t : ℝ) (U : E → ℝ), Continuous U →
    moment (lift h R K) (straight (h+1) a B) t (piece i g (fun _ : Unit => U) ()) =
      k * crossMoment R K i (h+j) a B t U := by
  obtain ⟨k,hk⟩ := radial_weighted_unrestricted h j g (fun c _ => hs c)
  refine ⟨k, ?_⟩
  intro R K hK a B t U hU
  rw [piece_reorder h i g hg R K hK a B t U hU, cross_reorder R K hK i (h+j) a B t U hU,
      ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [hk v _ (radialTest_measurable i R K hK a B t U y v), ← integral_const_mul,
      ← integral_add_left_eq_self (fun r : ℝ => if |v| ≤ r then
        k*r*(r^2-v^2)^(h+j)*radialTest i R K a B t U y v r else 0) R]
  apply integral_congr_ae
  filter_upwards with s
  simp only [radialTest,add_sub_cancel_left]
  by_cases hw : (s,y) ∈ K <;> by_cases hv : |v| ≤ R+s <;> by_cases hb : a*v + B y ≤ t <;>
    simp only [hw,hv,hb,and_true,and_false,if_false,if_true] <;> ring

#print axioms piece_even
#print axioms piece_odd
end Arnold1987.Iter
