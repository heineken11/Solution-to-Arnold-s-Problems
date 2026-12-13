import LowSigned

/-! Hyperbolicity and complete zero set of the signed profile of an ordered lift. -/
open Real Set Function Filter Topology
noncomputable section
namespace ArnoldHyper

theorem signed_hyper {D : ℝ} (hd : D < 0) {m : ℕ} (hm : 0 < m) {u : ℤ → ℝ}
    (hu : StrictMono u) (hs : ∀ i, u (i+2*m) = u i + 2*π) : Hyper D (signedProduct m u) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (hu (show (-1:ℤ) < 0 by decide))
  let v : Fin (2*m) → ℝ := fun i => u i - c
  have hv : StrictMono v := by
    intro i j hij
    exact sub_lt_sub_right (hu (show (i:ℤ) < j by omega)) c
  have hw (i : Fin (2*m)) : v i ∈ Ioo (0:ℝ) (2*π) := by
    have hl := hu.monotone (show (0:ℤ) ≤ i by omega)
    have hh := hu.monotone (show (i:ℤ) ≤ -1+2*m by omega)
    rw [hs] at hh
    unfold v
    exact ⟨by linarith, by linarith⟩
  have he : signedProduct m u = -(fun x => profile v (x+(-c))) := by
    funext x
    simp only [signedProduct, Pi.neg_apply, profile, v]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show x + -c - (u i - c) = x-u i by ring]
  rw [he]
  exact ((sorted_product hd hm v hv hw).1.translated (-c)).negate

theorem signed_step {m : ℕ} {u : ℤ → ℝ} (hs : ∀ i, u (i+2*m) = u i + 2*π) (i k : ℤ) :
    u (i+2*m*k) = u i + 2*π*k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show i+2*(m:ℤ)*(↑k+1) = i+2*m*k+2*m by ring, hs, ih]
    push_cast
    ring
  | pred k ih =>
    have hh := hs (i+2*m*(-↑k-1))
    rw [show i+2*(m:ℤ)*(-↑k-1)+2*m=i+2*m*(-↑k) by ring, ih] at hh
    push_cast at hh ⊢
    linarith

theorem signed_root {m : ℕ} (hm : 0 < m) {u : ℤ → ℝ} (_hu : StrictMono u)
    (hs : ∀ i, u (i+2*m) = u i + 2*π) (x : ℝ) :
    signedProduct m u x = 0 ↔ ∃ i, u i = x := by
  simp only [signedProduct, neg_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨i,k,hk⟩
    exact ⟨i+2*m*k, by rw [signed_step hs]; linarith⟩
  · rintro ⟨j,rfl⟩
    have hn : (0:ℤ) < 2*m := by omega
    let i : Fin (2*m) := ⟨(j%(2*m:ℤ)).toNat, by
      have hh := Int.emod_lt_of_pos j hn
      omega⟩
    have hi : (i:ℤ) = j%(2*m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j hn.ne')
    let k := j/(2*m:ℤ)
    have he : (i:ℤ) + 2*m*k = j := by rw [hi]; exact Int.emod_add_mul_ediv j (2*m)
    have hh := signed_step hs i k
    rw [he] at hh
    exact ⟨i,k,by linarith⟩

#print axioms signed_hyper
#print axioms signed_root
end ArnoldHyper
