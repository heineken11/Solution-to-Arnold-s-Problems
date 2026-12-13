import IterPieces
import IterPiece
import IterCross
import IterRotate
import IterBall
import IterVolume
import IterDouble

/-! The weighted closure theorem and its application to twice-lifted balls. -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]

theorem good_lift (h : ℕ) (R : ℝ) {K : Set (ℝ × E)} (hK : IsCompact K)
    (hr : ∀ w ∈ K, 0 < R+w.1) (hk : Good K) : Good (lift h R K) := by
  intro X A B t w hB ht hw
  obtain ⟨a,u,L,ha,ha0,hu,hL,eq⟩ := rotate_lift (h:=h) R K B t w hB hw
  simp_rw [eq]
  apply pieces_suffice h _ (lift_compact h R hK) (fun x => straight (h+1) (a x) (L x)) t u hu
  intro i n g U hg hs hU
  rcases Nat.even_or_odd n with ⟨j,hj⟩|⟨j,hj⟩
  · rw [← two_mul] at hj
    subst n
    obtain ⟨k,hk'⟩ := piece_even (E:=E) h i j g hg hs
    have eq' (x : X) :
        moment (lift h R K) (straight (h+1) (a x) (L x)) (t x) (piece i g U x) =
        k * crossMoment R K i (h+j) (a x) (L x) (t x) (U x) :=
      hk' R K hK (a x) (L x) (t x) (U x) (hU.cont x)
    simp_rw [eq']
    exact (Built.const k).mul (built_cross R K hK hr hk i (h+j) a L t U ha ha0 hL ht hU)
  · subst n
    have eq' (x : X) :
        moment (lift h R K) (straight (h+1) (a x) (L x)) (t x) (piece i g U x) = 0 :=
      piece_odd h i j g hg hs R K hK (a x) (L x) (t x) (U x) (hU.cont x)
    simp_rw [eq']
    exact Built.const 0

def regroup (d f : ℕ) : Axis d × Transverse f →ₗ[ℝ] ℝ × (Transverse d × Transverse f) where
  toFun w := (w.1.1,w.1.2,w.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma weight_pull {X F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A : (X → ℝ) → Prop}
    (l : G →ₗ[ℝ] F) {w : X → F → ℝ} (hw : Weight A F w) :
    Weight A G (fun x y => w x (l y)) := by
  induction hw with
  | coeff h => exact Weight.coeff h
  | lin L => exact Weight.lin (L.comp l)
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem regroup_good {d f : ℕ} {K : Set (Axis d × Transverse f)} (hk : Good K) :
    Good {w : ℝ × (Transverse d × Transverse f) | ((w.1,w.2.1),w.2.2) ∈ K} := by
  intro X A B t w hB ht hw
  have hh := hk (fun x => (B x).comp (regroup d f)) t _
    (fun y => hB (regroup d f y)) ht (weight_pull (regroup d f) hw)
  convert hh using 1
  funext x
  unfold moment
  exact (volume_preserving_prodAssoc.integral_comp
    MeasurableEquiv.prodAssoc.measurableEmbedding _).symm

theorem two_lifts (h d f : ℕ) {ρ δ : ℝ} (hd : 0 < δ) (hp : δ < ρ) (hr : ρ+δ < 1) :
    IsCompact (doubleTube h d f ρ δ) ∧ Good (doubleTube h d f ρ δ) := by
  let K := lift d ρ (ball f δ)
  let S := {w : ℝ × (Transverse (d+1) × Transverse f) | ((w.1,w.2.1),w.2.2) ∈ K}
  have hc : IsCompact K := lift_compact d ρ (ball_compact f hd)
  have hc' : IsCompact S := by
    have hS : S = (regroup (d+1) f) '' K := by
      ext w
      exact ⟨fun h => ⟨((w.1,w.2.1),w.2.2),h,rfl⟩,by rintro ⟨u,hu,rfl⟩; exact hu⟩
    rw [hS]
    exact hc.image (regroup _ _).continuous_of_finiteDimensional
  have hpos : ∀ w ∈ ball f δ, 0 < ρ+w.1 := by
    intro w hw
    change w.1^2 + ‖w.2‖^2 ≤ δ^2 at hw
    have hb := abs_le.mp (bound2 w.1 δ hd.le (by linarith [sq_nonneg ‖w.2‖]))
    linarith [hb.1]
  refine ⟨lift_compact h 1 hc',good_lift h 1 hc' ?_
    (regroup_good (good_lift d ρ (ball_compact f hd) hpos (good_ball _ hd)))⟩
  intro w hw
  let r := Real.sqrt (w.1^2+‖w.2.1‖^2)
  change (r-ρ)^2 + ‖w.2.2‖^2 ≤ δ^2 at hw
  have hb := abs_le.mp (bound2 (r-ρ) δ hd.le (by linarith [sq_nonneg ‖w.2.2‖]))
  have hs : |w.1| ≤ r := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg ‖w.2.1‖])
  linarith [hb.2, (abs_le.mp hs).1]

theorem double_algebraic (h d f : ℕ) {ρ δ : ℝ} (hd : 0 < δ) (hp : δ < ρ) (hr : ρ+δ < 1)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ (Ambient h d f)) :
    ∃ P : MvPolynomial (Option (Option ι)) ℝ, P ≠ 0 ∧
    ∀ (B : Ambient h d f →ₗ[ℝ] ℝ) (t z : ℝ),
      (z = volume.real (doubleTube h d f ρ δ ∩ {y | B y ≤ t}) ∨
       z = volume.real (doubleTube h d f ρ δ ∩ {y | t ≤ B y})) →
      MvPolynomial.eval (cutArgs b B t z) P = 0 := by
  obtain ⟨hc,hg⟩ := two_lifts h d f hd hp hr
  exact hg.algebraic hc b

#print axioms good_lift
#print axioms double_algebraic
end Arnold1987.Iter
