import TubeUpper
import TubeSupport

/-! Binding the polynomial upper bounds to the two actual half-space volumes. -/
noncomputable section
namespace Arnold1987.AllDims
open MeasureTheory MvPolynomial
variable {h d : ℕ} {e : ℝ}

private theorem side_fit (P : Caps h d e) (he : 0 < e) (he1 : e < 1)
    (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c z : ℝ) (hw : 0 < normAll p q b)
    (hz : z = cutAll e p q b c ∨ z = upperAll e p q b c) :
    ∃ t, Fits (vec p q b c z) (aAll p q b) t ∧ |t| = |c/normAll p q b| ∧
      (0 < aAll p q b → aAll p q b ^ (2*h+1) * z = value P.M P.T e (aAll p q b) t) := by
  have hf := vec_fits p q b c z hw
  rcases hz with rfl|rfl
  · exact ⟨_,hf,rfl,P.cut he he1 p q b c hw⟩
  · refine ⟨-(c/normAll p q b),by simpa only [Fits, neg_sq] using hf,abs_neg _,?_⟩
    intro ha
    rw [upper_reductionAll he he1 p q b c hw ha,neg_div]
    exact (P.eval_value he _ _ _ (by rw [norm_neg]; exact unitAll _ _ _ hw)).symm

theorem upper_inside_real (P : Caps h d e) (hd : 0 < d) (he : 0 < e) (he1 : e < 1)
    (hT : ∀ a t, P.T (-a) (-t) = -P.T a t) :
    ∃ Q : RawHD h d, Q ≠ 0 ∧ degreeOf (.inl 2) Q ≤ 12 ∧
      ∀ (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c : ℝ),
      0 < normAll p q b → Cross e p q b c → ∀ z, (z = cutAll e p q b c ∨ z = upperAll e p q b c) →
      eval (vec p q b c z) Q = 0 := by
  obtain ⟨Q,hQ,hQ',k⟩ := upper_inside P he hT
  refine ⟨Q,hQ,hQ',?_⟩
  intro p q b c hw hc z hz
  obtain ⟨t,hf,ht,hr⟩ := side_fit P he he1 p q b c z hw hz
  apply k _ _ _ hf
  have ha : 0 ≤ aAll p q b := div_nonneg (Real.sqrt_nonneg _) hw.le
  rcases ha.eq_or_lt with h0|ha
  · exact Or.inr h0.symm
  have hi : |t| < e+aAll p q b := by
    rw [ht]
    exact abs_lt.mpr ((support_iff hd he he1 p q b c hw).mp hc)
  exact Or.inl ⟨ha,(abs_lt.mp hi).1,(abs_lt.mp hi).2,hr ha⟩

theorem upper_all_real (P : Caps h d e) (he : 0 < e) (he1 : e < 1)
    (hT : ∀ a t, P.T (-a) (-t) = -P.T a t)
    (hC : ∀ a t, P.T a t - P.T (-a) t = mass h d e a) :
    ∃ Q : RawHD h d, Q ≠ 0 ∧ degreeOf (.inl 2) Q ≤ 14 ∧
      ∀ (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c : ℝ),
      0 < normAll p q b → ∀ z, (z = cutAll e p q b c ∨ z = upperAll e p q b c) →
      eval (vec p q b c z) Q = 0 := by
  obtain ⟨Q,hQ,hQ',k⟩ := upper_all P he hT hC
  refine ⟨Q,hQ,hQ',?_⟩
  intro p q b c hw z hz
  obtain ⟨t,hf,_,hr⟩ := side_fit P he he1 p q b c z hw hz
  apply k _ _ _ hf
  have ha : 0 ≤ aAll p q b := div_nonneg (Real.sqrt_nonneg _) hw.le
  rcases ha.eq_or_lt with h0|ha
  · exact Or.inr h0.symm
  exact Or.inl ⟨ha,hr ha⟩

#print axioms upper_inside_real
#print axioms upper_all_real
end Arnold1987.AllDims
