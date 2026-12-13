import IterStep

noncomputable section
namespace Arnold1987.Iter
open MeasureTheory Set
open scoped Classical
variable {X E : Type} {A : (X → ℝ) → Prop} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma clipped_integral (h k : ℕ) {r a x : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    (∫ v : ℝ, if |v| ≤ r ∧ a*v ≤ x then (r^2-v^2)^h * v^k else 0) =
      (if -a*r ≤ x then latitudePrim id r (x/a) h k - latitudePrim id r (-r) h k else 0) -
      (if a*r ≤ x then latitudePrim id r (x/a) h k - latitudePrim id r r h k else 0) := by
  have hi : (fun v : ℝ => if |v| ≤ r ∧ a*v ≤ x then (r^2-v^2)^h * v^k else 0) =
      (Icc (-r) (min r (x/a))).indicator (fun v => (r^2-v^2)^h * v^k) := by
    funext v
    have equ : (|v| ≤ r ∧ a*v ≤ x) ↔ v ∈ Icc (-r) (min r (x/a)) := by
      rw [abs_le, mem_Icc, le_min_iff, le_div_iff₀ ha, mul_comm v a, and_assoc]
    simp only [Set.indicator, equ]
  rw [hi, integral_indicator measurableSet_Icc]
  by_cases hx : a*r ≤ x
  · have hl : -a*r ≤ x := by linarith [mul_nonneg ha.le hr]
    rw [if_pos hx, if_pos hl, min_eq_left ((le_div_iff₀ ha).2 (by linarith)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      latitudePrim_eq]
    ring
  rw [if_neg hx, sub_zero, min_eq_right ((div_le_iff₀ ha).2 (by linarith))]
  by_cases hl : -a*r ≤ x
  · rw [if_pos hl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ((le_div_iff₀ ha).2 (by linarith : -r*a ≤ x)),
      latitudePrim_eq]
  rw [if_neg hl, Icc_eq_empty_of_lt ((div_lt_iff₀ ha).2 (by linarith))]
  simp

private lemma flat_integral (h k : ℕ) {r x : ℝ} (hr : 0 ≤ r) :
    (∫ v : ℝ, if |v| ≤ r ∧ (0:ℝ)*v ≤ x then (r^2-v^2)^h * v^k else 0) =
      (if 0 ≤ x then latitudePrim id r r h k - latitudePrim id r (-r) h k else 0) := by
  by_cases hx : 0 ≤ x
  · have hi : (fun v : ℝ => if |v| ≤ r ∧ (0:ℝ)*v ≤ x then (r^2-v^2)^h * v^k else 0) =
        (Icc (-r) r).indicator (fun v => (r^2-v^2)^h * v^k) := by
      funext v
      simp [abs_le,hx,Set.indicator]
    rw [hi, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r), latitudePrim_eq,if_pos hx]
  simp [hx]

private lemma wsum {ι : Type} (s : Finset ι) (f : ι → X → E → ℝ)
    (hf : ∀ i, Weight A E (f i)) : Weight A E (fun x z => ∑ i ∈ s, f i x z) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Weight.coeff (A:=A) (E:=E) (Built.const 0))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/-- A family of linear maps is a polynomial weight whenever each fixed
point evaluation is constructible. -/
theorem Weight.family [FiniteDimensional ℝ E] (B : X → E →ₗ[ℝ] ℝ)
    (hB : ∀ y, Built A (fun x => B x y)) : Weight A E (fun x y => B x y) := by
  let b := Module.finBasis ℝ E
  let f := fun i (x : X) (z : E) => (b.coord i) z * B x (b i)
  have he : (fun x y => B x y) = (fun x z => ∑ i, f i x z) := by
    funext x z
    have H := congrArg (B x) (b.sum_repr z)
    rw [map_sum] at H
    simpa only [map_smul, smul_eq_mul] using H.symm
  rw [he]
  exact wsum _ f (fun i => (Weight.lin (b.coord i)).mul (Weight.coeff (hB (b i))))

private lemma w_snd {f : X → E → ℝ} (hf : Weight A E f) :
    Weight A (ℝ × E) (fun x w => f x w.2) := by
  induction hf with
  | coeff h => exact Weight.coeff h
  | lin l => exact Weight.lin (l.comp (LinearMap.snd ℝ ℝ E))
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

private lemma w_sub {f g : X → E → ℝ} (hf : Weight A E f) (hg : Weight A E g) :
    Weight A E (fun x w => f x w - g x w) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((Weight.coeff (Built.const (-1))).mul hg)

private lemma w_pow {f : X → E → ℝ} (hf : Weight A E f) (i : ℕ) :
    Weight A E (fun x w => f x w ^ i) := by
  induction i with
  | zero => simpa only [pow_zero] using (Weight.coeff (A:=A) (E:=E) (Built.const 1))
  | succ i ih => simpa only [pow_succ] using ih.mul hf

private lemma w_prim {r y : X → E → ℝ} (hr : Weight A E r) (hy : Weight A E y) (n i : ℕ) :
    Weight A E (fun x w => latitudePrim id (r x w) (y x w) n i) := by
  induction n generalizing i with
  | zero => exact (w_pow hy _).mul (Weight.coeff (Built.const _))
  | succ n ih => exact w_sub ((w_pow hr 2).mul (ih i)) (ih (i+2))

private lemma w_cont [FiniteDimensional ℝ E] {f : X → E → ℝ}
    (hf : Weight A E f) (x : X) : Continuous (f x) := by
  induction hf with
  | coeff _ => exact continuous_const
  | lin l => exact l.continuous_of_finiteDimensional
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]

private lemma integrable_cut {K : Set (ℝ × E)} (hK : IsCompact K)
    (B : (ℝ × E) →ₗ[ℝ] ℝ) (t : ℝ) {f : X → ℝ × E → ℝ} (hf : Weight A (ℝ × E) f)
    (x : X) : Integrable (fun w : ℝ × E => if w ∈ K ∧ B w ≤ t then f x w else 0) := by
  let S := K ∩ {w | B w ≤ t}
  have hs : IsCompact S := hK.inter_right
    (isClosed_le B.continuous_of_finiteDimensional continuous_const)
  have h : Integrable (S.indicator (f x)) :=
    ((w_cont hf x).continuousOn.integrableOn_compact hs).integrable_indicator hs.measurableSet
  convert h using 1
  funext w
  simp [S, Set.indicator]

/-- Integrating one clipped polynomial latitude gives a difference of two
weighted moments of the original set. At zero axial coefficient the whole
latitude is either included or excluded. -/
theorem built_cross (R : ℝ) (K : Set (ℝ × E)) (hK : IsCompact K)
    (hr : ∀ w ∈ K, 0 < R+w.1) (hk : Good K) (i n : ℕ)
    (a : X → ℝ) (B : X → E →ₗ[ℝ] ℝ) (t : X → ℝ) (U : X → E → ℝ)
    (ha : Built A a) (ha0 : ∀ x, 0 ≤ a x)
    (hB : ∀ y, Built A (fun x => B x y)) (ht : Built A t) (hU : Weight A E U) :
    Built A (fun x => crossMoment R K i n (a x) (B x) (t x) (U x)) := by
  let r := fun (_ : X) (w : ℝ × E) => R+w.1
  let s := fun (x : X) (w : ℝ × E) => (t x - B x w.2) / a x
  let L := fun (x : X) (w : ℝ × E) => latitudePrim id (r x w) (-(r x w)) n i
  let H := fun (x : X) (w : ℝ × E) => latitudePrim id (r x w) (r x w) n i
  let T := fun (x : X) (w : ℝ × E) => latitudePrim id (r x w) (s x w) n i
  let F := fun (x : X) (w : ℝ × E) => r x w * (T x w - L x w) * U x w.2
  let G := fun (x : X) (w : ℝ × E) => r x w * (T x w - H x w) * U x w.2
  let D := fun (x : X) (w : ℝ × E) => r x w * (H x w - L x w) * U x w.2
  have wr : Weight A (ℝ × E) r :=
    (Weight.coeff (Built.const R)).add (Weight.lin (LinearMap.fst ℝ ℝ E))
  have ws : Weight A (ℝ × E) s :=
    (w_sub (Weight.coeff ht) (w_snd (Weight.family B hB))).mul (Weight.coeff ha.inv)
  have wL : Weight A (ℝ × E) L := by
    apply w_prim wr
    simpa only [neg_one_mul] using (Weight.coeff (Built.const (-1))).mul wr
  have wH : Weight A (ℝ × E) H := w_prim wr wr _ _
  have wT : Weight A (ℝ × E) T := w_prim wr ws _ _
  have wF : Weight A (ℝ × E) F := (wr.mul (w_sub wT wL)).mul (w_snd hU)
  have wG : Weight A (ℝ × E) G := (wr.mul (w_sub wT wH)).mul (w_snd hU)
  have wD : Weight A (ℝ × E) D := (wr.mul (w_sub wH wL)).mul (w_snd hU)
  have hF := hk (fun x => affine (-(a x)) (B x)) (fun x => t x + a x*R) F
    (fun w => (ha.neg.mul (Built.const w.1)).add (hB w.2))
    (ht.add (ha.mul (Built.const R))) wF
  have hG := hk (fun x => affine (a x) (B x)) (fun x => t x - a x*R) G
    (fun w => (ha.mul (Built.const w.1)).add (hB w.2))
    (ht.sub (ha.mul (Built.const R))) wG
  have hD := hk (fun x => affine 0 (B x)) t D
    (fun w => ((Built.const 0).mul (Built.const w.1)).add (hB w.2)) ht wD
  convert ha.cond (hF.sub hG) hD using 1
  funext x
  unfold crossMoment moment
  by_cases hx : 0 < a x
  · rw [if_pos hx, ← integral_sub (integrable_cut hK _ _ wF x) (integrable_cut hK _ _ wG x)]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ K
    · have hL : affine (-(a x)) (B x) w ≤ t x + a x * R ↔
          -a x * (R+w.1) ≤ t x-B x w.2 := by
        change -a x*w.1 + B x w.2 ≤ _ ↔ _
        constructor <;> intro H <;> linarith
      have hR : affine (a x) (B x) w ≤ t x - a x * R ↔
          a x * (R+w.1) ≤ t x-B x w.2 := by
        change a x*w.1 + B x w.2 ≤ _ ↔ _
        constructor <;> intro H <;> linarith
      simp only [hw, if_true, true_and, hL, hR, ← le_sub_iff_add_le,
        mul_comm (_ ^ i) (_ ^ n), clipped_integral n i (hr w hw).le hx]
      dsimp only [F,G,r,L,H,T,s]
      split_ifs <;> ring
    simp [hw]
  rw [if_neg hx]
  have hz : a x = 0 := (ha0 x).antisymm (le_of_not_gt hx) |>.symm
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ K
  · have hD : affine 0 (B x) w ≤ t x ↔ 0 ≤ t x-B x w.2 := by
      change 0*w.1 + B x w.2 ≤ _ ↔ _
      simp [sub_nonneg]
    simp only [hw, if_true, true_and, hD, hz, ← le_sub_iff_add_le,
      mul_comm (_ ^ i) (_ ^ n), flat_integral n i (hr w hw).le]
    dsimp only [D,r,L,H]
    split_ifs <;> ring
  simp [hw]

#print axioms built_cross

end Arnold1987.Iter
