import LowDegree
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {m : ℤ}

def lowSine (m : ℤ) (x : ℝ) := Real.sin (m*x)

theorem wave_deriv (m : ℤ) : deriv (lowSine m) = fun x => Real.cos (m*x) * m := by
  ext x
  have hh := ((hasDerivAt_id' x).const_mul (m:ℝ)).sin
  simpa only [mul_one] using hh.deriv

theorem wave_second (m : ℤ) (x : ℝ) :
    deriv (deriv (lowSine m)) x = -(m:ℝ)^2 * Real.sin (m*x) := by
  rw [wave_deriv, (((hasDerivAt_id' x).const_mul (m:ℝ)).cos.mul_const (m:ℝ)).deriv]
  ring

theorem wave_hyper (hd : D < 0) (hm : 0 < m) : Hyper D (lowSine m) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨by unfold lowSine; fun_prop, ?_, ?_⟩
  · intro x
    simp only [lowSine, mul_add, Real.sin_add_int_mul_two_pi]
  intro x
  let s := Real.sin (m*x)
  let c := Real.cos (m*x)
  have he : det D (lowSine m) x =
      D*(D-1)*(D-(m:ℝ)^2)*s^2 - ((D-1)*m)^2*c^2 := by
    rw [det, wave_second, wave_deriv, lowSine]
    unfold s c
    ring
  rw [he]
  have hn := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hd (show D-1 < 0 by linarith))
    (show D-(m:ℝ)^2 < 0 by linarith [sq_nonneg (m:ℝ)])
  rcases eq_or_ne s 0 with hz|hz
  · have hc : c^2 = 1 := by
      have ht : s^2 + c^2 = 1 := Real.sin_sq_add_cos_sq _
      rw [hz] at ht
      linarith
    have hu : (D - 1) * m ≠ 0 := mul_ne_zero (by linarith) hp.ne'
    rw [hz,hc]
    linarith [sq_pos_of_ne_zero hu]
  · exact sub_neg.mpr ((mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero hz)).trans_le
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- The angular difference between the lifted phase and -m x remains in
a single half-circle. Consequently the turn is exactly -2πm. -/
theorem wave_turn (hd : D < 0) (hm : 0 < m) : turn D (lowSine m) = -(m:ℝ)*(2*π) := by
  have hf := wave_hyper hd hm
  obtain ⟨A,L,h⟩ := hf.phase
  obtain ⟨k,hk⟩ := turn_integral hf
  let g (x : ℝ) := A x + m*x
  have hc : Continuous g := h.smA.continuous.add (continuous_const.mul continuous_id)
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos (x : ℝ) : 0 < Real.cos (g x) := by
    apply pos_of_mul_pos_right _ (Real.exp_pos (L x)).le
    rw [show g x = A x + (m : ℝ)*x by rfl, Real.cos_add, mul_sub,
      ← mul_assoc, ← mul_assoc (Real.exp (L x)) (Real.sin (A x)), ← h.cos,
      ← h.sin, wave_deriv, lowSine]
    have hn (a b : ℝ) (he : a^2+b^2 = 1) : 0 < b*m*b - D*a*a := by
      rcases eq_or_ne a 0 with hz|hz
      · rw [hz] at he ⊢
        nlinarith [congrArg (fun r : ℝ => r*m) he]
      · nlinarith [mul_neg_of_neg_of_pos hd (sq_pos_of_ne_zero hz),
          mul_nonneg hp.le (sq_nonneg b)]
    exact hn _ _ (Real.sin_sq_add_cos_sq _)
  have he : g (2*π) = g 0 + ((k+m:ℤ):ℝ)*(2*π) := by
    have hs := h.step 0
    rw [zero_add,hk] at hs
    unfold g
    rw [hs, Int.cast_add]
    ring
  have hp0 : 0 < 2*π := by positivity
  have hkm : k + m = 0 := by
    rcases lt_trichotomy (k+m) 0 with l|l|l
    · have hlt : ((k+m:ℤ):ℝ) ≤ -1 := by exact_mod_cast (show k+m ≤ -1 by omega)
      have hs : g 0 - π ∈ Icc (g (2*π)) (g 0) :=
        ⟨by nlinarith, by linarith⟩
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hp0.le hc.continuousOn hs
      have ht := hpos x
      rw [hx, Real.cos_sub_pi] at ht
      linarith [hpos 0]
    · exact l
    · have hgt : (1:ℝ) ≤ ((k+m:ℤ):ℝ) := by exact_mod_cast (show 1 ≤ k+m by omega)
      have hs : g 0 + π ∈ Icc (g 0) (g (2*π)) :=
        ⟨by linarith, by nlinarith⟩
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc hp0.le hc.continuousOn hs
      have ht := hpos x
      rw [hx, Real.cos_add_pi] at ht
      linarith [hpos 0]
  rw [hk, show k = -m by omega, Int.cast_neg]

theorem negative_degrees_realize (hd : D < 0) (hm : 0 < m) :
    ∃ f : Space D, turn D f.fn = -(m:ℝ)*(2*π) :=
  ⟨⟨lowSine m,wave_hyper hd hm⟩, wave_turn hd hm⟩

#print axioms negative_degrees_realize
end ArnoldHyper
