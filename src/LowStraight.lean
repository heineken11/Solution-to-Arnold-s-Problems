import LowProduct

/-! Straightening an infinite root labelling compatibly with translation of labels. -/
noncomputable section
namespace ArnoldHyper
open Real Set

/-- Average displacement of labelled roots from the regular grid. -/
def y0 (m : ℕ) (u : ℤ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (2*m), (u j - j*π/m))/(2*m)

def straight (m : ℕ) (u : ℤ → ℝ) (t : ℝ) (i : ℤ) :=
  (1-t)*u i + t*(y0 m u + i*π/m)

variable {m : ℕ} {u : ℤ → ℝ}

theorem straight_strict (hm : 0 < m) (hu : StrictMono u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    StrictMono (straight m u t) := by
  intro i j hij
  have hh : (i:ℝ)*π/m < j*π/m :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) pi_pos)
      (by exact_mod_cast hm)
  have h := blend_pos ht (sub_pos.mpr (hu hij)) (sub_pos.mpr hh)
  unfold straight
  linarith

theorem straight_period (hm : 0 < m) (hs : ∀ i, u (i+2*m) = u i + 2*π)
    (t : ℝ) (i : ℤ) : straight m u t (i+2*m) = straight m u t i + 2*π := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold straight
  rw [hs]
  push_cast
  field_simp
  ring

private lemma shift_sum (v : ℤ → ℝ) (n : ℕ) (hp : ∀ i, v (i+n) = v i) (k : ℤ) :
    ∑ j ∈ Finset.range n, v (j+k) = ∑ j ∈ Finset.range n, v j := by
  let S (i : ℤ) := ∑ j ∈ Finset.range n, v (j+i)
  have he (i : ℤ) : S (i+1) = S i := by
    have h := Finset.sum_range_succ' (fun j : ℕ => v (j+i)) n
    rw [Finset.sum_range_succ] at h
    have h1 (j : ℕ) : v (((j+1 : ℕ) : ℤ)+i) = v (j+(i+1)) := by congr 1; omega
    simp only [h1, Int.natCast_zero, zero_add, show (n:ℤ)+i = i+n by omega, hp] at h
    exact (add_right_cancel h).symm
  change S k = _
  induction k using Int.induction_on with
  | zero => simp [S]
  | succ k ih => exact (he _).trans ih
  | pred k ih => rw [← he, sub_add_cancel]; exact ih

theorem y0_shift (hm : 0 < m) (hs : ∀ i, u (i+2*m) = u i + 2*π) (k : ℤ) :
    y0 m (fun i => u (i+k)) = y0 m u + k*π/m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let v : ℤ → ℝ := fun i => u i - i*π/m
  have hp (i : ℤ) : v (i + ((2*m : ℕ) : ℤ)) = v i := by
    unfold v
    push_cast
    rw [hs]
    field_simp
    ring
  have he (j : ℕ) : u (j+k) - j*π/m = v (j+k) + k*π/m := by
    unfold v
    push_cast
    ring
  unfold y0
  simp only [he, Finset.sum_add_distrib, shift_sum v (2*m) hp, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, v]
  push_cast
  field_simp
  ring_nf
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem straight_shift (hm : 0 < m) (hs : ∀ i, u (i+2*m) = u i + 2*π)
    (t : ℝ) (k i : ℤ) : straight m (fun j => u (j+k)) t i = straight m u t (i+k) := by
  unfold straight
  rw [y0_shift hm hs]
  push_cast
  ring

theorem straight_zero (m : ℕ) (u : ℤ → ℝ) : straight m u 0 = u := by
  funext i
  simp [straight]

theorem straight_one (m : ℕ) (u : ℤ → ℝ) (i : ℤ) : straight m u 1 i = y0 m u + i*π/m := by
  simp [straight]

theorem y0_grid (hm : 0 < m) (a : ℝ) : y0 m (fun i => a+i*π/m) = a := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  simp [y0]
  field_simp

theorem straight_grid (hm : 0 < m) (a t : ℝ) :
    straight m (fun i => a+i*π/m) t = fun i : ℤ => a+i*π/m := by
  funext i
  simp only [straight, y0_grid hm]
  ring

theorem y0_cont (m : ℕ) : Continuous (y0 m) := by
  unfold y0
  fun_prop

theorem straight_cont (m : ℕ) : Continuous (fun p : (ℤ → ℝ) × ℝ => straight m p.1 p.2) := by
  apply continuous_pi
  intro i
  unfold straight
  have hc := y0_cont m
  fun_prop

#print axioms straight_shift
#print axioms straight_grid
#print axioms straight_cont
end ArnoldHyper
