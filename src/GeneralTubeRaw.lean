import GeneralTubePoly

/-! Elimination of the two normalization radicals in all transverse dimensions. -/
noncomputable section
namespace Arnold1987.Higher
open MeasureTheory MvPolynomial

/-- Raw coordinates consist of the three x-normal coefficients, the offset,
the candidate volume, and all 2d transverse normal coordinates. -/
abbrev Idx (d : ℕ) := Fin 5 ⊕ Fin (2*d)
abbrev RawD (d : ℕ) := MvPolynomial (Idx d) ℝ
abbrev InputD (d : ℕ) := Idx d → ℝ
def vec {d : ℕ} (p q r : ℝ) (b : Transverse d) (c z : ℝ) : InputD d :=
  Sum.elim (fun i => if i = 0 then p else if i = 1 then q else if i = 2 then r
    else if i = 3 then c else z) (fun i => b i)

variable {d : ℕ}

def P₀ : RawD d := X (.inl 0) ^ 2 + X (.inl 1) ^ 2 + X (.inl 2) ^ 2
def N₀ : RawD d := P₀ + ∑ i : Fin (2*d), X (.inr i) ^ 2
def B₀ : RawD d := X (.inl 3) ^ 2

def Fits (v : InputD d) (a t : ℝ) : Prop :=
  eval v N₀ * a^2 = eval v P₀ ∧ eval v N₀ * t^2 = eval v B₀

lemma eval_P (p q r : ℝ) (b : Transverse d) (c z : ℝ) :
    eval (vec p q r b c z) P₀ = p^2+q^2+r^2 := by
  simp only [P₀,map_add,map_pow,eval_X]
  rfl

lemma eval_N (p q r : ℝ) (b : Transverse d) (c z : ℝ) :
    eval (vec p q r b c z) N₀ = p^2+q^2+r^2+‖b‖^2 := by
  rw [N₀,map_add,eval_P,eval_sum,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,map_pow,eval_X]
  rfl

lemma eval_B (p q r : ℝ) (b : Transverse d) (c z : ℝ) :
    eval (vec p q r b c z) B₀ = c^2 := by
  rw [B₀,map_pow,eval_X]
  rfl

def ratio (p q r : ℝ) (b : Transverse d) :=
  Real.sqrt (p^2+q^2+r^2)/Real.sqrt (p^2+q^2+r^2+‖b‖^2)
def quotC (p q r : ℝ) (b : Transverse d) (c : ℝ) :=
  c / Real.sqrt (p^2+q^2+r^2+‖b‖^2)

theorem vec_fits (p q r : ℝ) (b : Transverse d) (c z : ℝ)
    (hw : 0 < p^2+q^2+r^2+‖b‖^2) :
    Fits (vec p q r b c z) (ratio p q r b) (quotC p q r b c) := by
  rw [Fits,eval_N,eval_P,eval_B,ratio,quotC,div_pow,div_pow,
      Real.sq_sqrt hw.le,Real.sq_sqrt (by positivity)]
  constructor <;> field_simp

/-- After multiplication by a power of N₀, every polynomial in normalized
parameters admits a four-term expression over the raw polynomials. -/
theorem four_termsD (P : Poly) :
    ∃ (n : ℕ) (r s u b : RawD d), ∀ (v : InputD d) (a t : ℝ), Fits v a t →
    eval v N₀ ^ n * eval (point a t (v (.inl 4))) P =
      eval v r + a*eval v s + t*eval v u + a*t*eval v b := by
  induction P using MvPolynomial.induction_on with
  | C k =>
    refine ⟨0, C k, 0, 0, 0, ?_⟩
    intros
    simp
  | add p q hp hq =>
    obtain ⟨n,r,s,u,b,h⟩ := hp
    obtain ⟨m,r',s',u',b',k⟩ := hq
    refine ⟨n+m, N₀^m*r + N₀^n*r', N₀^m*s + N₀^n*s',
      N₀^m*u + N₀^n*u', N₀^m*b + N₀^n*b', ?_⟩
    intro v a t hv
    rw [map_add, pow_add, mul_add, mul_assoc, mul_comm (eval v N₀ ^ n) (eval v N₀ ^ m),
      mul_assoc, mul_left_comm (eval v N₀ ^ n) (eval v N₀ ^ m), mul_left_comm (eval v N₀ ^ m) (eval v N₀ ^ n) (eval (point a t (v (.inl 4))) q), h v a t hv, k v a t hv]
    simp only [map_add, map_mul, map_pow]
    ring
  | mul_X p i hp =>
    obtain ⟨n,r,s,u,b,h⟩ := hp
    have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases3 with rfl | rfl | rfl
    · refine ⟨n+1, P₀*s, N₀*r, P₀*b, N₀*u, ?_⟩
      intro v a t hv
      rw [map_mul, eval_X, pow_succ', mul_assoc, ← mul_assoc (eval v N₀ ^ n), h v a t hv]
      simp only [map_mul, ← hv.1, show point a t (v (.inl 4)) 0 = a from rfl]
      ring
    · refine ⟨n+1, B₀*u, B₀*b, N₀*r, N₀*s, ?_⟩
      intro v a t hv
      rw [map_mul, eval_X, pow_succ', mul_assoc, ← mul_assoc (eval v N₀ ^ n), h v a t hv]
      simp only [map_mul, ← hv.2, show point a t (v (.inl 4)) 1 = t from rfl]
      ring
    · refine ⟨n, r*X (.inl 4), s*X (.inl 4), u*X (.inl 4), b*X (.inl 4), ?_⟩
      intro v a t hv
      rw [map_mul, eval_X, ← mul_assoc, h v a t hv]
      simp only [map_mul, eval_X, show point a t (v (.inl 4)) 2 = v (.inl 4) from rfl]
      ring

/-- Norm over the two independent signs, with both denominators cleared. -/
def normPoly (r s u b : RawD d) : RawD d :=
  (N₀^2*r^2 + N₀*P₀*s^2 - N₀*B₀*u^2 - P₀*B₀*b^2)^2 -
  4*N₀*P₀*(N₀*r*s - B₀*u*b)^2

theorem norm_identity (v : InputD d) (a t : ℝ) (hv : Fits v a t) (r s u b : RawD d) :
    eval v (normPoly r s u b) = eval v N₀ ^ 4 *
    ((eval v r + a*eval v s + t*eval v u + a*t*eval v b) *
     (eval v r + (-a)*eval v s + t*eval v u + (-a)*t*eval v b) *
     (eval v r + a*eval v s + (-t)*eval v u + a*(-t)*eval v b) *
     (eval v r + (-a)*eval v s + (-t)*eval v u + (-a)*(-t)*eval v b)) := by
  simp only [normPoly, map_mul, map_add, map_sub, map_pow, map_ofNat, ← hv.1, ← hv.2]
  ring

/-- Descent gives an identity on all four sign choices, even when some coincide. -/
theorem descent (P : Poly) :
    ∃ (n : ℕ) (Q : RawD d), ∀ (v : InputD d) (a t : ℝ), Fits v a t →
    eval v Q = eval v N₀ ^ 4 *
    ((eval v N₀ ^ n * eval (point a t (v (.inl 4))) P) *
     (eval v N₀ ^ n * eval (point (-a) t (v (.inl 4))) P) *
     (eval v N₀ ^ n * eval (point a (-t) (v (.inl 4))) P) *
     (eval v N₀ ^ n * eval (point (-a) (-t) (v (.inl 4))) P)) := by
  obtain ⟨n,r,s,u,b,h⟩ := four_termsD (d:=d) P
  refine ⟨n, normPoly r s u b, ?_⟩
  intro v a t hv
  have ha : Fits v (-a) t := by simpa only [Fits, neg_sq] using hv
  have ht : Fits v a (-t) := by simpa only [Fits, neg_sq] using hv
  have hat : Fits v (-a) (-t) := by simpa only [Fits, neg_sq] using hv
  rw [h v a t hv, h v (-a) t ha, h v a (-t) ht, h v (-a) (-t) hat]
  exact norm_identity v a t hv r s u b


theorem joint (d : ℕ) (K e : ℝ) :
    ∃ Q : RawD d, Q ≠ 0 ∧ ∀ (p q r : ℝ) (b : Transverse d) (c z : ℝ),
      0 < p^2+q^2+r^2+‖b‖^2 →
      (0 < ratio p q r b →
        z = reducedD d K e (ratio p q r b) (quotC p q r b c) ∨
        z = reducedD d K e (ratio p q r b) (-quotC p q r b c)) →
      eval (vec p q r b c z) Q = 0 := by
  obtain ⟨n,Q,hQ⟩ := descent (d:=d) (cert d K e)
  refine ⟨Q,?_,?_⟩
  · obtain ⟨z,hp,hm⟩ := test d K e
    let x := vec 1 0 0 (0 : Transverse d) 0 z
    have hw : eval x N₀ = 1 := by unfold x; rw [eval_N]; norm_num
    have hf : Fits x 1 0 := by
      unfold Fits
      rw [hw]
      unfold x
      rw [eval_P,eval_B]
      norm_num
    have h := hQ x 1 0 hf
    intro he
    rw [he, map_zero, hw, show x (.inl 4) = z from rfl, neg_zero] at h
    simp only [one_pow, one_mul] at h
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hm) hp) hm) h.symm
  · intro p q r b c z hw hz
    rw [hQ _ _ _ (vec_fits p q r b c z hw),show vec p q r b c z (.inl 4) = z from rfl]
    have hp : 0 ≤ ratio p q r b := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    by_cases h : ratio p q r b = 0
    · have h₀ := cert_zero d K e (ratio p q r b) (quotC p q r b c) z (fun hn => (hn h).elim)
      rw [h₀]; simp
    · rcases hz (lt_of_le_of_ne hp (Ne.symm h)) with h₁|h₂
      · rw [cert_zero _ _ _ _ _ _ (fun _ => h₁)]; simp
      · rw [cert_zero d K e (ratio p q r b) (-quotC p q r b c) z (fun _ => h₂)]; simp

#print axioms joint
end Arnold1987.Higher
