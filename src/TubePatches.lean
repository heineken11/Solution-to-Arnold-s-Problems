import TubePatchDomains
import TubeContinuation

/-! # The polynomial relation holds on every required branch patch -/
noncomputable section
namespace Arnold1987.AllDims
open MvPolynomial Filter Topology

theorem patches {h d : ℕ} {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (M T : ℝ → ℝ → ℝ) (C : ℝ → ℝ)
    (hD : ∀ a t, T a t - M (-a) t = C a - M a (-t))
    (hC : ∀ a t, T a t - T (-a) t = C a) (hneg : ∀ a, C (-a) = - C a)
    (Q : RawHD h d) (allCuts : Bool)
    (hq : ∀ (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c z : ℝ),
      0 < normAll p q b → 0 < aAll p q b →
      (allCuts = true ∨ (-(e+aAll p q b) < c/normAll p q b ∧ c/normAll p q b < e+aAll p q b)) →
      aAll p q b^(2*h+1) * z = value M T e (aAll p q b) (c/normAll p q b) →
      eval (vec p q b c z) Q = 0)
    (i : Fin 14) (hi : allCuts = true ∨ i.val < 12) :
    BranchPatch (2*h+1) Q (rows M T C i) := by
  obtain ⟨σ,τ,a,t,hs,ht,ha,ha',hw⟩ := signed_chambers he he1 M T C hD hC hneg allCuts i hi
  refine ⟨σ,τ,a,t,hs,ht,ha,ha',?_⟩
  filter_upwards [hw] with w hw
  intro p q b c z hn hA hB hz
  apply hq p q b c z hn
  · rw [hA]
    exact hw.1
  · rw [hA,hB]
    exact hw.2.1
  · have hs' : σ^(2*h+1) = σ := by rw [pow_add,pow_mul,hs,one_pow,pow_one,one_mul]
    rw [hA,hB, hw.2.2, ← hz, mul_pow, hs']
    linear_combination -(w.1^(2*h+1) * z) * hs

#print axioms patches
end Arnold1987.AllDims
