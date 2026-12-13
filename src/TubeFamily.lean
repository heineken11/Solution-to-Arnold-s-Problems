import TubeUniversal
import GeneralTubeAllVolume
import GeneralTubeMoments

/-! The two-cap representation, the polynomial moment theorem and descent
give one nonzero joint relation, with no excluded orientation or tangency. -/
noncomputable section
namespace Arnold1987.AllDims
open MeasureTheory MvPolynomial
variable {d : ℕ} {e : ℝ}

theorem slice_formula (h : ℕ) (hd : 0 < d) (he : 0 < e) :
    ∃ F : ChoicePair → Poly, ∀ (a t : ℝ) (b : Transverse d), a^2+‖b‖^2=1 →
    ∃ i, reducedAll h e a t b = eval (point a t 0) (F i) := by
  choose P hp using fun i : Option Bool => Higher.polySlice_poly hd he (polyAll h)
    (X 0) (X 1) (endpoint i (C e) (X 0) (X 1))
  choose Q hq using fun i : Option Bool => Higher.polySlice_poly hd he (polyAll h)
    (-X 0) (X 1) (endpoint i (C e) (-X 0) (X 1))
  refine ⟨fun ij => C (radialFactor h) * (P ij.1-Q ij.2), ?_⟩
  intro a t b hu
  obtain ⟨i,hi⟩ := lower_choice e a t
  obtain ⟨j,hj⟩ := lower_choice e (-a) t
  have hp' := hp i (point a t 0) b
  have hq' := hq j (point a t 0) b
  have heval (k : Option Bool) (x y : Poly) :
      eval (point a t 0) (endpoint k (C e) x y) =
      endpoint k e (eval (point a t 0) x) (eval (point a t 0) y) := by
    unfold endpoint
    split_ifs <;> simp only [map_neg,eval_C,map_add]
  simp only [heval, eval_X, map_neg, show point a t 0 0 = a from rfl,
    show point a t 0 1 = t from rfl, neg_sq] at hp' hq'
  refine ⟨(i,j), ?_⟩
  simp only [reducedAll,map_mul,eval_C,map_sub,hp' hu hi.symm,hq' hu hj.symm]

/-- Every sphere tube with an odd core dimension ≥3 and positive even transverse
dimension has algebraic volumes in the original coordinates of every cut. -/
theorem algebraic_family (h : ℕ) (hd : 0 < d) (he : 0 < e) (he1 : e < 1) :
    ∃ Q : RawHD h d, Q ≠ 0 ∧ ∀ (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c : ℝ),
      0 < normAll p q b →
      eval (vec p q b c (cutAll e p q b c)) Q = 0 ∧
      eval (vec p q b c (upperAll e p q b c)) Q = 0 := by
  obtain ⟨F,hF⟩ := slice_formula h hd he
  obtain ⟨Q,hQ,hQ'⟩ := universal h d (2*h+1) F
  refine ⟨Q,hQ,?_⟩
  intro p q b c hw
  constructor
  · apply hQ' _ _ _ _ _ hw
    intro ha
    left
    unfold Match
    rw [volume_reductionAll he he1 _ _ _ _ hw ha]
    exact hF _ _ _ (unitAll _ _ _ hw)
  · apply hQ' _ _ _ _ _ hw
    intro ha
    right
    unfold Match
    rw [upper_reductionAll he he1 _ _ _ _ hw ha,neg_div]
    exact hF _ _ _ (by rw [norm_neg]; exact unitAll _ _ _ hw)

#print axioms algebraic_family
end Arnold1987.AllDims
