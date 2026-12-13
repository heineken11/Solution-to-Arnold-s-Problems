import GeneralTubeSlice

/-! Tubes around even-dimensional spheres in all odd ambient dimensions. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {h d : ℕ}

abbrev XY (h d : ℕ) := (ℝ × Transverse (h+1)) × Transverse d

def tubeAll (h d : ℕ) (e : ℝ) : Set (XY h d) :=
  {w | (Real.sqrt (w.1.1^2+‖w.1.2‖^2)-1)^2+‖w.2‖^2 ≤ e^2}

def cutAll (e p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c : ℝ) : ℝ :=
  volume.real (tubeAll h d e ∩ {w | p*w.1.1+⟪q,w.1.2⟫+⟪b,w.2⟫ ≤ c})

def upperAll (e p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c : ℝ) : ℝ :=
  volume.real (tubeAll h d e ∩ {w | c ≤ p*w.1.1+⟪q,w.1.2⟫+⟪b,w.2⟫})

def normAll (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) :=
  Real.sqrt (p^2+‖q‖^2+‖b‖^2)

def aAll (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) :=
  Real.sqrt (p^2+‖q‖^2)/normAll p q b

def bAll (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) :=
  (-(normAll p q b)⁻¹) • b

theorem unitAll (p : ℝ) (q : Transverse (h+1)) (b : Transverse d)
    (hw : 0 < normAll p q b) : aAll p q b ^ 2 + ‖bAll p q b‖^2 = 1 := by
  unfold aAll bAll
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, inv_pow, div_pow,
    Real.sq_sqrt (by positivity)]
  have heq : normAll p q b ^ 2 = p^2+‖q‖^2+‖b‖^2 := Real.sq_sqrt (by positivity)
  field_simp
  linarith

end Arnold1987
