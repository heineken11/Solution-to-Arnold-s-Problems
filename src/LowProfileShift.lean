import LowSigned
open Real Set Function Filter Topology
noncomputable section
namespace ArnoldHyper

private lemma prod_step {n : ℕ} (hn : 0 < n) (f : ℤ → ℝ)
    (hf : ∀ i, f (i+n) = -f i) (j : ℤ) :
    (∏ i : Fin n, f (i + (j+1))) = -(∏ i : Fin n, f (i+j)) := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Fin.prod_univ_castSucc,Fin.prod_univ_succ (fun i => f ((i.val:ℤ)+j))]
    simp only [Fin.coe_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ,
      Nat.cast_zero, Nat.cast_succ, zero_add]
    have h : f ((n:ℤ) + (j+1)) = -f j := by
      rw [show (n:ℤ)+(j+1) = j+(n+1:ℕ) by push_cast; ring, hf]
    rw [h, mul_neg, mul_comm _ (f j)]
    simp_rw [show ∀ i : Fin n, (i.val:ℤ)+(j+1) = ((i.val:ℤ)+1)+j by intro; ring]

theorem signed_shift {m : ℕ} (hm : 0 < m) {u : ℤ → ℝ}
    (hs : ∀ i, u (i+2*m) = u i + 2*π) (k : ℤ) (hk : Even k) :
    signedProduct m (fun i => u (i+k)) = signedProduct m u := by
  funext x
  let f := fun i : ℤ => Real.sin ((x-u i)/2)
  have hf (i : ℤ) : f (i+(2*m:ℕ)) = -f i := by
    unfold f
    push_cast
    rw [hs, show (x-(u i + 2*π))/2 = (x-u i)/2 - π by ring, Real.sin_sub_pi]
  let g := fun j : ℤ => ∏ i : Fin (2*m), f (i+j)
  have hg : Antiperiodic g 1 := prod_step (by omega) f hf
  obtain ⟨l,rfl⟩ := hk
  have H := hg.periodic_two_mul.zsmul l 0
  rw [zsmul_eq_mul, mul_one, mul_two, zero_add] at H
  simpa only [signedProduct, g, f, add_zero] using congrArg Neg.neg H

private lemma signed_up_aux {n : ℕ} (hn : Odd n) {u : ℤ → ℝ}
    (hu : StrictMono u) (hs : u (n+1 : ℕ) = u 0 + 2*π) :
    0 < deriv (fun x => -∏ i : Fin (n+1), Real.sin ((x-u i)/2)) (u 0) := by
  let G := fun x => ∏ i : Fin n, Real.sin ((u i.succ - x)/2)
  have heq : (fun x => -∏ i : Fin (n+1), Real.sin ((x-u i)/2)) =
      (fun x => Real.sin ((x-u 0)/2) * G x) := by
    funext x
    rw [Fin.prod_univ_succ]
    have hneg (i : Fin n) : Real.sin ((x-u i.succ)/2) =
        (-1) * Real.sin ((u i.succ-x)/2) := by
      rw [show (x-u i.succ)/2 = -((u i.succ-x)/2) by ring, Real.sin_neg, neg_one_mul]
    simp_rw [hneg]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hn.neg_one_pow]
    simp [G]
  have hpos : 0 < G (u 0) := by
    apply Finset.prod_pos
    intro i _
    have hl := hu (show (0:ℤ) < i.succ.val by simp)
    have hh := hu (show (i.succ.val:ℤ) < (n+1:ℕ) by simp)
    rw [hs] at hh
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  have hd : DifferentiableAt ℝ G (u 0) := by
    apply DifferentiableAt.fun_finset_prod
    intro i _
    fun_prop
  have hf : HasDerivAt (fun x => Real.sin ((x-u 0)/2)) (1/2) (u 0) := by
    simpa using (((hasDerivAt_id' (u 0)).sub_const (u 0)).div_const 2).sin
  rw [heq, (hf.fun_mul hd.hasDerivAt).deriv]
  simp only [sub_self,zero_div,Real.sin_zero,zero_mul,add_zero]
  exact mul_pos (by norm_num) hpos

theorem signed_up {m : ℕ} (hm : 0 < m) {u : ℤ → ℝ} (hu : StrictMono u)
    (hs : ∀ i, u (i+2*m) = u i + 2*π) : 0 < deriv (signedProduct m u) (u 0) := by
  have hn : Odd (2*m-1) := by rw [Nat.odd_iff]; omega
  have hsn : u ((2*m-1+1):ℕ) = u 0 + 2*π := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*m)]
    simpa using hs 0
  have ht := signed_up_aux hn hu hsn
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*m)] at ht
  exact ht

#print axioms signed_up

#print axioms signed_shift
end ArnoldHyper
