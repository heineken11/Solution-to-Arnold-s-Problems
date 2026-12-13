import GermsBound
/-! Backward control of truncated coefficient norms for every depth. -/
set_option maxHeartbeats 850000
noncomputable section
namespace ArnoldGerms
open PowerSeries Filter Finset

def base (h : S) (t : Word) : S := run h (word t)
def partialWord (h : S) (t : Word) (i : ℕ) : S := run h (copies (true :: t) i ++ word t)
def cost (h : S) (t : Word) (d n : ℕ) : ℝ :=
  3/4 * J (base h t - X) n + 2 * ‖coeff (d+1) (base h t - X)‖

variable {h x : S} {k d : ℕ} {r : ℝ}

theorem comp_sub (f g : S) (hx : Fix x) :
    comp (f-g) x = comp f x - comp g x :=
  by unfold comp; rw [← PowerSeries.coe_substAlgHom hx.sub, map_sub]

theorem partial_rec (hh : Fix h) (t : Word) (i : ℕ) :
    partialWord h t (i+1) - base h t =
      comp (run h (true::t)-X) (partialWord h t i) +
      (partialWord h t i - base h t) := by
  have hx : Fix (partialWord h t i) := run_fix hh _
  rw [comp_sub _ _ hx, comp_X_left hx, sub_add_sub_cancel]
  unfold partialWord
  rw [copies,List.append_assoc,run_append hh]

theorem iter_bound (hh : Fix h) (t : Word) (hd : 0 < d) (hr : Small r d)
    (hs : Same (d+1) (base h t) X) (hc : ‖coeff (d+1) (base h t-X)‖ ≤ r/16)
    (n : ℕ) (hg : ∀ m < n, J (base h t-X) m ≤ r) (i : ℕ) (hi : i ≤ 2^d) :
    (2:ℝ)^d * J (partialWord h t i - base h t) n ≤ i * cost h t d n := by
  induction n generalizing i with
  | zero =>
    have hp : 0 ≤ cost h t d 0 := by
      unfold cost
      have := J_nonneg (base h t-X) 0
      positivity
    simpa [J] using mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp
  | succ n ih =>
    have hg' := hg n (Nat.lt_succ_self _)
    have hcn : cost h t d n ≤ r := by
      unfold cost
      linarith [hr.pos]
    have hsub (j : ℕ) (hj : j ≤ 2^d) : J (partialWord h t j - base h t) n ≤ r := by
      have hj' : (j:ℝ) ≤ 2^d := by exact_mod_cast hj
      have h := ih (fun m hm => hg _ (by omega)) j hj
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^d)
      exact h.trans ((mul_le_mul_of_nonneg_left hcn (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hj' hr.pos.le))
    induction i with
    | zero =>
      have he : partialWord h t 0 = base h t := rfl
      simp [he,J]
    | succ i hik =>
      have hil : i ≤ 2^d := by omega
      have hJ : J (partialWord h t i) n ≤ 1 + 2*r := by
        have h1 := J_add (partialWord h t i - base h t) (base h t) n
        have h2 := J_add (base h t - X) X n
        rw [sub_add_cancel] at h1 h2
        linarith [J_X n, hsub i hil]
      have hrot := rotation_bound hh t hd hr hs n (run_fix hh _) hJ
      rw [partial_rec hh t i, Nat.cast_succ, add_mul,one_mul,add_comm ((i:ℝ)*cost h t d (n+1))]
      refine (mul_le_mul_of_nonneg_left (J_add _ _ _) (by positivity : 0 ≤ (2:ℝ)^d)).trans ?_
      rw [mul_add]
      exact add_le_add hrot (hik hil)

/-- If the residual after rotation is small, every truncated jet of the
starting displacement is small too. This is the only inverse estimate needed. -/
theorem inverse_bound (hh : Fix h) (t : Word) (hd : 0 < d) (hr : Small r d)
    (hs : Same (d+1) (base h t) X) (hc : ‖coeff (d+1) (base h t-X)‖ ≤ r/16)
    (n : ℕ) (hnext : J (base h (next t d)-X) n ≤ r/8) : J (base h t-X) n ≤ r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpre : ∀ m < n, J (base h t-X) m ≤ r :=
      fun m hm => ih m hm ((J_mono _ hm.le).trans hnext)
    have hiter := iter_bound hh t hd hr hs hc n hpre _ le_rfl
    rw [Nat.cast_pow,Nat.cast_ofNat] at hiter
    have hcst := le_of_mul_le_mul_left hiter (by positivity : 0 < (2:ℝ)^d)
    have he : partialWord h t (2^d) = base h (next t d) := by
      rw [base,next_word]; rfl
    rw [he,cost] at hcst
    have hz := J_sub (base h (next t d)-X) (base h (next t d)-base h t) n
    rw [show (base h (next t d)-X) - (base h (next t d)-base h t) = base h t-X by ring] at hz
    linarith

#print axioms inverse_bound
end ArnoldGerms
