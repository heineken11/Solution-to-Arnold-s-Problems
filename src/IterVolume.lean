import IterDefs
import IterAlgebraic

/-! Polynomial relations for both half-space volumes in the coordinates
of any chosen basis. The zero normal and all offsets are included. -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory Set
open scoped Classical
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The extra coordinates are volume (none) and offset (some none).
The others evaluate the normal covector on each basis vector. -/
def cutArgs (b : Module.Basis ι ℝ E) (B : E →ₗ[ℝ] ℝ) (t z : ℝ) :
    Option (Option ι) → ℝ :=
  fun i => i.elim z (fun j => j.elim t (fun k => B (b k)))

private def normal (b : Module.Basis ι ℝ E) (x : Option ι → ℝ) : E →ₗ[ℝ] ℝ :=
  ∑ i, x (some i) • b.coord i

private lemma normal_eval (b : Module.Basis ι ℝ E) (B : E →ₗ[ℝ] ℝ) (t : ℝ) :
    normal b (fun j => j.elim t (fun k => B (b k))) = B := by
  ext y
  have H := congrArg (B) (b.sum_repr y)
  rw [map_sum] at H
  simp only [normal, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Option.elim_some]
  simp only [map_smul, smul_eq_mul] at H
  exact Eq.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)) H

omit [Fintype ι] in
private lemma coord_sum {X : Type} {A : (X → ℝ) → Prop} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i, Built A (f i)) : Built A (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Built.const (A:=A) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private lemma normal_built (b : Module.Basis ι ℝ E) (y : E) :
    Built coords (fun x => normal b x y) := by
  simp only [normal, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply coord_sum
  intro i
  exact (Built.atom ⟨some i,rfl⟩).mul (Built.const _)

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

private lemma moment_one {K : Set E} (hK : IsCompact K) (B : E →ₗ[ℝ] ℝ) (t : ℝ) :
    moment K B t (fun _ => 1) = volume.real (K ∩ {y | B y ≤ t}) := by
  have h : IsCompact (K ∩ {y | B y ≤ t}) :=
    hK.inter_right (isClosed_le B.continuous_of_finiteDimensional continuous_const)
  rw [← integral_indicator_one h.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  simp [Set.indicator]

/-- For every real basis a single nonzero polynomial works for all cuts
on both sides. The coefficients of the normal, the offset and the volume
are independent polynomial variables. -/
theorem Good.algebraic {ι : Type} [Fintype ι] {K : Set E} (hk : Good K) (hK : IsCompact K)
    (b : Module.Basis ι ℝ E) :
    ∃ P : MvPolynomial (Option (Option ι)) ℝ, P ≠ 0 ∧
    ∀ (B : E →ₗ[ℝ] ℝ) (t z : ℝ),
      (z = volume.real (K ∩ {y | B y ≤ t}) ∨ z = volume.real (K ∩ {y | t ≤ B y})) →
      MvPolynomial.eval (cutArgs b B t z) P = 0 := by
  have ht : Built coords (fun x : Option ι → ℝ => x none) := Built.atom ⟨none,rfl⟩
  have hw : Weight coords E (fun (_ : Option ι → ℝ) _ => 1) := Weight.coeff (Built.const 1)
  have hlo := hk (normal b) (fun x => x none) _ (normal_built b) ht hw
  have hhi := hk (fun x => -normal b x) (fun x => -(x none)) _
    (fun y => (normal_built b y).neg) ht.neg hw
  obtain ⟨P,hP,hp⟩ := hlo.algebraic
  obtain ⟨Q,hQ,hq⟩ := hhi.algebraic
  refine ⟨P*Q,mul_ne_zero hP hQ,?_⟩
  intro B t z hz
  let x : Option ι → ℝ := fun j => j.elim t (fun k => B (b k))
  have hx : normal b x = B := normal_eval b B t
  have ht' : x none = t := rfl
  rw [map_mul]
  rcases hz with rfl|rfl
  · apply mul_eq_zero_of_left
    specialize hp x
    dsimp only at hp
    rw [hx,ht',moment_one hK] at hp
    exact hp
  · apply mul_eq_zero_of_right
    specialize hq x
    dsimp only at hq
    rw [hx,ht',moment_one hK] at hq
    simpa only [LinearMap.neg_apply, neg_le_neg_iff] using hq

#print axioms Good.algebraic

end Arnold1987.Iter
