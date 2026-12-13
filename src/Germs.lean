import GermsStep
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Arnold 1992-5 — unbounded prescribed growth, two formal generators
This addresses the formal series alternative on p. 82 of Arnold's Problems.
The conclusion uses the usual multiplicity, the order of the displacement. The
subsequence is strictly increasing and the ratio to 1 + A tends to infinity.
The construction here operates jet by jet and makes no convergence assertion.
-/
set_option maxHeartbeats 600000
noncomputable section
namespace ArnoldGerms
open PowerSeries Filter

def seq (A : ℕ → ℝ) : ℕ → Stage :=
  Nat.rec start (fun j s => (extend A j s).choose)

theorem step (A : ℕ → ℝ) (j : ℕ) : Connect A j (seq A j) (seq A (j+1)) :=
  (extend A j (seq A j)).choose_spec

theorem increase_d (A : ℕ → ℝ) : StrictMono (fun j => (seq A j).d) :=
  strictMono_nat_of_lt_succ fun j => (step A j).degree

theorem increase_len (A : ℕ → ℝ) : StrictMono (fun j => (seq A j).len) :=
  strictMono_nat_of_lt_succ fun j => (step A j).length

theorem same_later (A : ℕ → ℝ) {j n : ℕ} (hj : j ≤ n) :
    Same ((seq A j).d + 2) (seq A n).h (seq A j).h := by
  induction n, hj using Nat.le_induction with
  | base => exact same_refl _ _
  | succ n hj ih =>
    exact ((step A n).preserve.weaken (Nat.add_le_add_right ((increase_d A).monotone hj) 2)).chain ih

/-- The diagonal coefficient has already stabilized by stage i. -/
def limit (A : ℕ → ℝ) : S := mk fun i => coeff i (seq A i).h

theorem stable (A : ℕ → ℝ) (j : ℕ) : Same ((seq A j).d + 2) (limit A) (seq A j).h := by
  intro i hi
  rw [limit, coeff_mk]
  rcases le_total j i with h | h
  · exact same_later A h i hi
  · have hd : i ≤ (seq A i).d := (increase_d A).id_le i
    exact (same_later A h i (by omega)).symm

theorem limit_tang (A : ℕ → ℝ) : Tang (limit A) :=
  (stable A 0).keep (seq A 0).tg (by omega)

theorem stable_words (A : ℕ → ℝ) (j : ℕ) (w : Word) :
    Same ((seq A j).d + 2) (run (limit A) w) (run (seq A j).h w) :=
  run_same (limit_tang A).1 (seq A j).tg.1 (stable A j) w

theorem finite_order (A : ℕ → ℝ) (w : Word) (hw : w ≠ []) :
    order (run (limit A) w - X) < ⊤ := by
  obtain ⟨i,hi,he⟩ := (step A w.length).locks w hw ((increase_len A).id_le w.length)
  apply lt_of_le_of_lt (PowerSeries.order_le i _) (ENat.coe_lt_top i)
  rw [map_sub, stable_words A (w.length+1) w i hi]
  exact sub_ne_zero.mpr he

/-- Natural-valued multiplicity. For the constructed pair each nonempty word has
finite order, so passage from extended natural numbers loses no information. -/
def mult (letters : Bool → S) (w : Word) : ℕ := (order (evaluate letters w - X)).toNat

def maxMult (letters : Bool → S) (n : ℕ) : ℕ :=
  (List.finite_length_eq Bool n).toFinset.sup (mult letters)

theorem le_maxMult (letters : Bool → S) (w : Word) :
    mult letters w ≤ maxMult letters w.length :=
  Finset.le_sup ((List.finite_length_eq Bool w.length).mem_toFinset.mpr rfl)

theorem attained (letters : Bool → S) (n : ℕ) :
    ∃ w : Word, w.length = n ∧ maxMult letters n = mult letters w := by
  have hn : (List.finite_length_eq Bool n).toFinset.Nonempty :=
    ⟨List.replicate n true, (List.finite_length_eq Bool n).mem_toFinset.mpr List.length_replicate⟩
  obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_sup _ hn (mult letters)
  exact ⟨w, (List.finite_length_eq Bool n).mem_toFinset.mp hw, he⟩

/-- The chosen word has *exactly* degree d+1 as fixed point multiplicity. -/
theorem selected_order (A : ℕ → ℝ) (j : ℕ) :
    mult (generators (limit A)) (word (seq A j).t) = (seq A (j+1)).d + 1 := by
  let w := word (seq A j).t
  let k := (seq A (j+1)).d + 1
  have hp : w ≠ [] := List.length_pos_iff.mp (seq A j).positive
  have hs : Same k (run (limit A) w) X :=
    ((stable_words A (j+1) w).weaken (Nat.le_succ k)).chain (step A j).high
  obtain ⟨i,hi,he⟩ := (step A j).locks w hp le_rfl
  have hi' : coeff i (run (limit A) w - X) ≠ 0 := by
    rw [map_sub, stable_words A (j+1) w i hi]
    exact sub_ne_zero.mpr he
  unfold mult
  change (order (run (limit A) w - X)).toNat = k
  apply Nat.cast_injective (R := ENat)
  rw [coe_toNat_order (order_finite_iff_ne_zero.mp (finite_order A w hp))]
  apply le_antisymm
  · exact (PowerSeries.order_le i hi').trans (ENat.coe_le_coe.mpr (Nat.le_of_lt_succ hi))
  · exact nat_le_order _ _ (fun n hn => by rw [map_sub,hs n hn,sub_self])

/-- Affirmative answer for two one-dimensional formal series, both with
zero constant coefficient and nonzero linear coefficient. -/
theorem formal_1992_5 (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) :
    ∃ letters : Bool → PowerSeries ℂ,
      (∀ a, constantCoeff (letters a) = 0 ∧ coeff 1 (letters a) ≠ 0) ∧
      (∀ w : List Bool, w ≠ [] → constantCoeff (evaluate letters w) = 0 ∧
        order (evaluate letters w - X) < ⊤) ∧
      ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ j, 0 < N j) ∧
        Tendsto (fun j => (maxMult letters (N j) : ℝ) / (1 + A (N j))) atTop atTop := by
  refine ⟨generators (limit A),
    fun a => ⟨generator_fix (limit_tang A).1 a, generator_linear (limit_tang A) a⟩,
    fun w hw => ⟨run_fix (limit_tang A).1 w, finite_order A w hw⟩,
    fun j => (seq A j).len, increase_len A, fun j => (seq A j).positive, ?_⟩
  apply tendsto_atTop.mpr
  intro p
  obtain ⟨n,hn⟩ := exists_nat_gt p
  apply eventually_atTop.mpr
  refine ⟨n, ?_⟩
  intro j hj
  have hpos : 0 < 1 + A (seq A j).len := add_pos_of_pos_of_nonneg one_pos (hA _)
  have he : (seq A (j+1)).d + 1 ≤ maxMult (generators (limit A)) (seq A j).len := by
    rw [← selected_order A j]
    exact le_maxMult _ _
  have bound : ((j:ℝ)+1) < maxMult (generators (limit A)) (seq A j).len / (1 + A (seq A j).len) :=
    (lt_div_iff₀ hpos).mpr ((step A j).bound.trans_le (Nat.cast_le.mpr
      ((Nat.le_succ _).trans he)))
  exact le_trans (show p ≤ (j:ℝ) + 1 by
    have hh : (n:ℝ) ≤ j := Nat.cast_le.mpr hj
    linarith) bound.le

#print axioms attained
#print axioms formal_1992_5
end ArnoldGerms
