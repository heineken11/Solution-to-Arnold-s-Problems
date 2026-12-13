import LowSigned
open Real Set Function Filter Topology
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {m : ℕ}

theorem RootLabel.shift {f : Space D} {u v : ℤ → ℝ}
    (h : RootLabel D m f u) (k : RootLabel D m f v) :
    ∃ i : ℤ, Even i ∧ ∀ j, v j = u (j+i) := by
  choose p hp using (show ∀ i, ∃ j, u j = v i from
    fun i => (h.root _).mp ((k.root _).mpr ⟨i,rfl⟩))
  have hi : StrictMono p := by
    intro i j hij
    apply h.inc.lt_iff_lt.mp
    rw [hp,hp]
    exact k.inc hij
  have hs : Surjective p := by
    intro j
    obtain ⟨i,hi⟩ := (k.root _).mp ((h.root _).mpr ⟨j,rfl⟩)
    exact ⟨i,h.inc.injective ((hp i).trans hi)⟩
  have he (i : ℤ) : p (i+1) = p i + 1 := by
    obtain ⟨j,hj⟩ := hs (p i + 1)
    have hji : i < j := hi.lt_iff_lt.mp (by omega)
    have := hi.monotone (show i + 1 ≤ j by omega)
    have := hi (show i < i + 1 by omega)
    omega
  have ha (j : ℤ) : p j = j + p 0 := by
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih => rw [he,ih]; ring
    | pred i ih =>
      have := he (-(i:ℤ)-1)
      rw [sub_add_cancel] at this
      omega
  refine ⟨p 0, (h.dir _).mp ?_,fun j => by rw [← ha,hp]⟩
  rw [hp]
  exact (k.dir _).mpr ⟨0,by norm_num⟩

#print axioms RootLabel.shift
end ArnoldHyper
