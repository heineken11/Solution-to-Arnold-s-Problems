import LowSigned
import LowShift
import LowProfileShift
import HyperbolicCircle
import LowProfile

/-! Regular grids of equally spaced simple roots form a circle, with
phase measured in units of one complete pair of adjacent crossings. -/
noncomputable section
namespace ArnoldHyper
open Real Set Function
open scoped ContDiff

private def grid (m : ℕ) (a : ℝ) (i : ℤ) : ℝ := a + i*π/m

private lemma grid_strict {m : ℕ} (hm : 0 < m) (a : ℝ) : StrictMono (grid m a) := by
  intro i j hij
  have h : (i:ℝ)*π/m < j*π/m := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast hij) pi_pos) (by exact_mod_cast hm)
  exact add_lt_add_left h a

private lemma grid_step {m : ℕ} (hm : 0 < m) (a : ℝ) (i : ℤ) :
    grid m a (i+2*m) = grid m a i + 2*π := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold grid
  push_cast
  field_simp
  ring

private lemma regular_circle_aux {D : ℝ} {m : ℕ} (hm : 0 < m)
    (γ : ℝ → Space D) (hγ : ∀ a, (γ a).fn = signedProduct m (grid m a))
    (hroot : ∀ a, RootLabel D m (γ a) (grid m a)) :
    Nonempty (Circle ≃ₜ Set.range γ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let G (a : ℝ) := γ (a/m)
  have he : Set.range G = Set.range γ := by
    ext f
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a/m,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a*m, by simp only [G, mul_div_cancel_right₀ _ hm'.ne']⟩
  rw [← he]
  apply circle_of_periodic
  · apply smooth_family_cont
    simp only [G, hγ, signedProduct, grid]
    apply ContDiff.neg
    apply contDiff_prod (t := Finset.univ)
      (f := fun (i : Fin (2*m)) (w : ℝ × ℝ) => Real.sin ((w.2-(w.1/m + (i.val:ℤ)*π/m))/2))
    intro i _
    fun_prop
  · intro a
    apply Space.ext
    have hu : grid m ((a+2*π)/m) = fun i => grid m (a/m) (i+2) := by
      funext i
      unfold grid
      push_cast
      ring
    simp only [G,hγ,hu]
    exact signed_shift hm (grid_step hm (a/m)) 2 (by decide)
  · intro a b h
    have hb : RootLabel D m (γ (b/m)) (grid m (a/m)) := by
      change γ (a/m) = γ (b/m) at h
      rw [← h]
      exact hroot _
    obtain ⟨i,⟨k,hk⟩,hi⟩ := (hroot (b/m)).shift hb
    refine ⟨k,?_⟩
    have h0 := hi 0
    simp only [grid, hk, zero_add, Int.cast_zero, zero_mul, zero_div, add_zero, Int.cast_add] at h0
    field_simp at h0
    linarith

private lemma prod_step_one {n : ℕ} (hn : 0 < n) (f : ℤ → ℝ)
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

theorem signed_dir {m : ℕ} (hm : 0 < m) {u : ℤ → ℝ} (hu : StrictMono u)
    (hs : ∀ i, u (i+2*m) = u i + 2*π) (i : ℤ) :
    0 < deriv (signedProduct m u) (u i) ↔ Even i := by
  have hh : 0 < deriv (signedProduct m (fun j => u (j+i))) (u i) := by
    have hu' : StrictMono (fun j => u (j+i)) := fun _ _ h => hu (add_lt_add_right h i)
    have hs' (j : ℤ) : u (j+2*m+i) = u (j+i) + 2*π := by
      rw [show j+2*m+i = j+i+2*m by omega, hs]
    simpa only [zero_add] using signed_up hm hu' hs'
  by_cases hi : Even i
  · rw [signed_shift hm hs i hi] at hh
    exact iff_of_true hh hi
  have he : Even (i-1) := by rw [Int.even_iff]; rw [Int.even_iff] at hi; omega
  have hk : signedProduct m (fun j => u (j+i)) = -signedProduct m u := by
    rw [← signed_shift hm hs (i-1) he]
    funext x
    let f := fun j : ℤ => Real.sin ((x-u j)/2)
    have hf (j : ℤ) : f (j+(2*m:ℕ)) = -f j := by
      unfold f
      push_cast
      rw [hs, show (x-(u j + 2*π))/2 = (x-u j)/2 - π by ring, Real.sin_sub_pi]
    have hh := prod_step_one (by omega : 0 < 2*m) f hf (i-1)
    rw [sub_add_cancel] at hh
    exact congrArg Neg.neg hh
  rw [hk, deriv.neg] at hh
  exact iff_of_false (by linarith) hi

theorem regular_circle {D : ℝ} (hd : D < 0) {m : ℕ} (hm : 0 < m)
    :
    ∃ γ : ℝ → Space D, Nonempty (Circle ≃ₜ Set.range γ) ∧
      (∀ a, (γ a).fn = signedProduct m (fun i : ℤ => a + i*π/m)) ∧
      ∀ a, RootLabel D m (γ a) (fun i : ℤ => a + i*π/m) := by
  let γ : ℝ → Space D := fun a => ⟨signedProduct m (grid m a),
    signed_hyper hd hm (grid_strict hm a) (grid_step hm a)⟩
  have hr (a : ℝ) : RootLabel D m (γ a) (grid m a) :=
    ⟨grid_strict hm a, grid_step hm a, signed_root hm (grid_strict hm a) (grid_step hm a),
      signed_dir hm (grid_strict hm a) (grid_step hm a)⟩
  exact ⟨γ, regular_circle_aux hm γ (fun _ => rfl) hr, fun _ => rfl, hr⟩

#print axioms regular_circle
end ArnoldHyper
