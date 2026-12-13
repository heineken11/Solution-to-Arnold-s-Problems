import GermsWeights

/-! Composition, variation of a jet, cyclic rotation and resonant cancellation. -/
set_option maxHeartbeats 650000
noncomputable section
namespace ArnoldGerms
open PowerSeries

/-- Composition of formal germs, with the outermost letter first. -/
def evaluate (letters : Bool → S) : Word → S
  | [] => X
  | a :: w => comp (letters a) (evaluate letters w)

def generators (h : S) : Bool → S
  | true => b • X
  | false => comp h (b⁻¹ • X)

abbrev run (h : S) (w : Word) : S := evaluate (generators h) w

variable {h g x y : S} {k d : ℕ}

theorem generator_fix (hh : Fix h) (a : Bool) : Fix (generators h a) := by
  cases a
  · exact hh.comp (fixX.scale b⁻¹)
  · exact fixX.scale b

theorem generator_linear (hh : Tang h) (a : Bool) : coeff 1 (generators h a) ≠ 0 := by
  cases a
  · rw [generators, comp_linear _ (fixX.scale b⁻¹), coeff_smul, coeff_one_X, hh.2]
    simpa using inv_ne_zero b0
  · simpa [generators] using b0

theorem run_nil (h : S) : run h [] = X := rfl
theorem run_cons (h : S) (a : Bool) (w : Word) :
    run h (a :: w) = comp (generators h a) (run h w) := rfl

theorem run_fix (hh : Fix h) (w : Word) : Fix (run h w) := by
  induction w with
  | nil => exact fixX
  | cons a w ih => exact (generator_fix hh a).comp ih

theorem run_L (hh : Fix h) (w : Word) : run h (true :: w) = b • run h w :=
  comp_scaled_X _ (run_fix hh w)

theorem run_B (hh : Fix h) (w : Word) : run h (false :: w) = comp h (b⁻¹ • run h w) := by
  rw [run_cons,generators,comp_assoc _ (fixX.scale b⁻¹) (run_fix hh w),
    comp_scaled_X b⁻¹ (run_fix hh w)]

theorem run_append (hh : Fix h) (w v : Word) :
    run h (w ++ v) = comp (run h w) (run h v) := by
  induction w with
  | nil => exact (comp_X_left (run_fix hh v)).symm
  | cons a w ih =>
    rw [List.cons_append,run_cons,run_cons,ih,comp_assoc _ (run_fix hh w) (run_fix hh v)]

theorem run_linear (hh : Tang h) (w : Word) : coeff 1 (run h w) = b ^ (excess w) := by
  induction w with
  | nil => simp [run_nil,excess]
  | cons a w ih =>
    cases a
    · rw [run_B hh.1, comp_linear _ ((run_fix hh.1 w).scale _), hh.2,
        coeff_smul, smul_eq_mul, ih, excess, zpow_sub₀ b0, zpow_one]
      ring
    · rw [run_L hh.1, coeff_smul, smul_eq_mul, ih, excess, zpow_add₀ b0, zpow_one]
      ring

theorem run_same (hh : Fix h) (hg : Fix g) (hs : Same k h g) (w : Word) :
    Same k (run h w) (run g w) := by
  induction w with
  | nil => exact same_refl _ _
  | cons a w ih =>
    cases a
    · rw [run_B hh, run_B hg]
      exact hs.comp (ih.scale _) ((run_fix hh w).scale _) ((run_fix hg w).scale _)
    · rw [run_L hh, run_L hg]
      exact ih.scale _

/-- Exact triangular variation of the coefficient at degree d+1. -/
theorem run_change (hh : Tang h) (hg : Tang g) (hs : Same (d+1) h g) (w : Word) :
    coeff (d+1) (run h w) - coeff (d+1) (run g w) =
    (coeff (d+1) h - coeff (d+1) g) * b ^ (excess w) * weight d w := by
  induction w with
  | nil => simp [run_nil, weight, events]
  | cons a w ih =>
    cases a
    · rw [run_B hh.1, run_B hg.1, comp_change hs ((run_same hh.1 hg.1 hs w).scale b⁻¹)
        ((run_fix hh.1 w).scale _) ((run_fix hg.1 w).scale _)]
      simp only [coeff_smul, smul_eq_mul, run_linear hh, hg.2]
      rw [← mul_sub, ih, weight_cons, excess, zpow_sub₀ b0, zpow_one,
          show b⁻¹ * b^(excess w) = b^(excess w) / b by ring, pow_succ]
      ring
    · rw [run_L hh.1,run_L hg.1,coeff_smul,coeff_smul,smul_eq_mul,smul_eq_mul,
          ← mul_sub,ih,excess,zpow_add₀ b0,zpow_one,
          show weight d (true::w) = weight d w from rfl]
      ring

theorem run_no_events (hh : Fix h) (w : Word) (hw : events w = []) :
    run h w = b^w.length • X := by
  induction w with
  | nil => simp [run_nil]
  | cons a w ih =>
    cases a
    · simp [events] at hw
    · rw [run_L hh,ih hw,List.length_cons,pow_succ',mul_smul]

theorem pure_ne (hh : Fix h) (w : Word) (hw : events w = []) (hn : w ≠ []) :
    coeff 1 (run h w) ≠ coeff 1 (X : S) := by
  rw [run_no_events hh w hw,coeff_smul,coeff_one_X,smul_eq_mul,mul_one]
  intro eq
  have eh : (-2:ℤ)^w.length = 1 := by
    apply Int.cast_injective (α := ℂ)
    unfold b at eq
    push_cast
    exact eq
  have e := congrArg Int.natAbs eh
  rw [Int.natAbs_pow] at e
  have e2 : (2:ℕ)^w.length = 2^0 := by exact e
  exact hn (List.length_eq_zero_iff.mp
    ((pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective e2))

theorem Same.tang (hs : Same k x X) (hk : 1 < k) : Tang x := by
  refine ⟨?_, (hs 1 hk).trans coeff_one_X⟩
  rw [Fix,← coeff_zero_eq_constantCoeff_apply,hs 0 (by omega), coeff_zero_X]

theorem same_succ_iff {n : ℕ} : Same (n+1) x y ↔ Same n x y ∧ coeff n x = coeff n y := by
  constructor
  · intro hs
    exact ⟨hs.weaken (by omega), hs _ (Nat.lt_succ_self _)⟩
  · rintro ⟨h,e⟩ i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
    · exact e
    · exact h _ hlt

theorem same_comp (hk : 1 < k) (hx : Same k x X) (hy : Same k y X) :
    Same k (comp x y) X ∧ coeff k (comp x y) = coeff k x + coeff k y := by
  have hs := hx.comp hy (hy.tang hk).1 fixX
  have hc := comp_change hx hy (hy.tang hk).1 fixX
  rw [comp_X_left fixX] at hs hc
  rw [(hy.tang hk).2,coeff_one_X,coeff_X,if_neg (ne_of_gt hk)] at hc
  simp at hc
  exact ⟨hs,hc⟩

theorem run_word (hh : Fix h) (t : Word) (k : ℕ) :
    coeff k (run h (word t)) = coeff k (run h t) * b^k := by
  rw [word,run_append hh,run_L hh,run_nil,coeff_scale_subst]

theorem rotate_same (hh : Fix h) (t : Word) (hs : Same k (run h (word t)) X) :
    Same k (run h (true::t)) X := by
  intro i hi
  have e := hs i hi
  rw [run_word hh, coeff_X] at e
  rw [run_L hh, coeff_smul, smul_eq_mul, coeff_X]
  by_cases h1 : i = 1
  · subst i
    rw [mul_comm]
    simpa using e
  · rw [if_neg h1] at e ⊢
    rw [(mul_eq_zero.mp e).resolve_right (pow_ne_zero i b0), mul_zero]

theorem copies_same (hh : Fix h) (w : Word) (hk : 1 < k)
    (hs : Same k (run h w) X) (n : ℕ) :
    Same k (run h (copies w n)) X ∧
    coeff k (run h (copies w n)) = n * coeff k (run h w) := by
  induction n with
  | zero =>
    rw [copies, run_nil, coeff_X, if_neg (ne_of_gt hk),Nat.cast_zero,zero_mul]
    exact ⟨same_refl _ _,rfl⟩
  | succ n ih =>
    rw [copies,run_append hh]
    obtain ⟨ha,hb⟩ := same_comp hk hs ih.1
    rw [hb, ih.2, Nat.cast_succ]
    exact ⟨ha,by ring⟩

/-- One step kills the current first nonlinear term for any input germ. -/
theorem kill (hh : Fix h) (t : Word) (hd : Odd d)
    (hs : Same (d+1) (run h (word t)) X) :
    Same (d+2) (run h (word (next t d))) X := by
  have hk : 1 < d+1 := Nat.succ_lt_succ hd.pos
  have hcs := copies_same hh _ hk (rotate_same hh t hs) (2^d)
  rw [next_word,run_append hh,same_succ_iff]
  obtain ⟨ha,hb⟩ := same_comp hk hcs.1 hs
  refine ⟨ha,?_⟩
  rw [hb,hcs.2,run_word hh,run_L hh,coeff_smul,smul_eq_mul,
      coeff_X,if_neg (ne_of_gt hk),Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  unfold b
  rw [hd.neg_pow]
  ring

#print axioms kill
#print axioms run_change
end ArnoldGerms
