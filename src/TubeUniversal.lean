import GeneralTubeAll
import GeneralTubePoly

/-! Raw coordinates for dimension (2h+3)+2d. The real variables indexed by
Fin 3 are one axial coefficient, the hyperplane offset and the volume. -/
noncomputable section
namespace Arnold1987.AllDims
open MeasureTheory MvPolynomial
abbrev Idx (h d : ℕ) := Fin 3 ⊕ Fin (2*(h+1)) ⊕ Fin (2*d)
abbrev RawHD (h d : ℕ) := MvPolynomial (Idx h d) ℝ
abbrev InputHD (h d : ℕ) := Idx h d → ℝ
variable {h d : ℕ}

def vec (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c z : ℝ) : InputHD h d :=
  Sum.elim (point p c z) (Sum.elim (fun i => q i) (fun i => b i))

def P₀ : RawHD h d := X (.inl 0) ^ 2 + ∑ i : Fin (2*(h+1)), X (.inr (.inl i)) ^ 2
def N₀ : RawHD h d := P₀ + ∑ i : Fin (2*d), X (.inr (.inr i)) ^ 2
def B₀ : RawHD h d := X (.inl 1) ^ 2

def Fits (v : InputHD h d) (a t : ℝ) : Prop :=
  eval v N₀ * a^2 = eval v P₀ ∧ eval v N₀ * t^2 = eval v B₀

lemma eval_P (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c z : ℝ) :
    eval (vec p q b c z) P₀ = p^2+‖q‖^2 := by
  rw [P₀,map_add,eval_sum,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,map_pow,eval_X]
  rfl

lemma eval_N (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c z : ℝ) :
    eval (vec p q b c z) N₀ = p^2+‖q‖^2+‖b‖^2 := by
  rw [N₀,map_add,eval_P,eval_sum,EuclideanSpace.norm_sq_eq b]
  simp only [Real.norm_eq_abs,sq_abs,map_pow,eval_X]
  rfl

lemma eval_B (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c z : ℝ) :
    eval (vec p q b c z) B₀ = c^2 := by
  rw [B₀,map_pow,eval_X]
  rfl

theorem vec_fits (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c z : ℝ)
    (hw : 0 < normAll p q b) :
    Fits (vec p q b c z) (aAll p q b) (c / normAll p q b) := by
  unfold normAll at hw
  have hw' := Real.sqrt_pos.mp hw
  rw [Fits,eval_N,eval_P,eval_B,aAll,normAll,div_pow,div_pow,
      Real.sq_sqrt hw'.le,Real.sq_sqrt (by positivity)]
  constructor <;> field_simp

/-- After multiplication by a power of N₀, every polynomial in normalized
parameters admits a four-term expression over the raw polynomials. -/
theorem four_termsD (P : Poly) :
    ∃ (n : ℕ) (r s u b : RawHD h d), ∀ (v : InputHD h d) (a t : ℝ), Fits v a t →
    eval v N₀ ^ n * eval (point a t (v (.inl 2))) P =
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
      mul_assoc, mul_left_comm (eval v N₀ ^ n) (eval v N₀ ^ m), mul_left_comm (eval v N₀ ^ m) (eval v N₀ ^ n) (eval (point a t (v (.inl 2))) q), h v a t hv, k v a t hv]
    simp only [map_add, map_mul, map_pow]
    ring
  | mul_X p i hp =>
    obtain ⟨n,r,s,u,b,h⟩ := hp
    have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases3 with rfl | rfl | rfl
    · refine ⟨n+1, P₀*s, N₀*r, P₀*b, N₀*u, ?_⟩
      intro v a t hv
      rw [map_mul, eval_X, pow_succ', mul_assoc, ← mul_assoc (eval v N₀ ^ n), h v a t hv]
      simp only [map_mul, ← hv.1, show point a t (v (.inl 2)) 0 = a from rfl]
      ring
    · refine ⟨n+1, B₀*u, B₀*b, N₀*r, N₀*s, ?_⟩
      intro v a t hv
      rw [map_mul, eval_X, pow_succ', mul_assoc, ← mul_assoc (eval v N₀ ^ n), h v a t hv]
      simp only [map_mul, ← hv.2, show point a t (v (.inl 2)) 1 = t from rfl]
      ring
    · refine ⟨n, r*X (.inl 2), s*X (.inl 2), u*X (.inl 2), b*X (.inl 2), ?_⟩
      intro v a t hv
      rw [map_mul, eval_X, ← mul_assoc, h v a t hv]
      simp only [map_mul, eval_X, show point a t (v (.inl 2)) 2 = v (.inl 2) from rfl]
      ring

/-- Norm over the two independent signs, with both denominators cleared. -/
def normPoly (r s u b : RawHD h d) : RawHD h d :=
  (N₀^2*r^2 + N₀*P₀*s^2 - N₀*B₀*u^2 - P₀*B₀*b^2)^2 -
  4*N₀*P₀*(N₀*r*s - B₀*u*b)^2

theorem norm_identity (v : InputHD h d) (a t : ℝ) (hv : Fits v a t) (r s u b : RawHD h d) :
    eval v (normPoly r s u b) = eval v N₀ ^ 4 *
    ((eval v r + a*eval v s + t*eval v u + a*t*eval v b) *
     (eval v r + (-a)*eval v s + t*eval v u + (-a)*t*eval v b) *
     (eval v r + a*eval v s + (-t)*eval v u + a*(-t)*eval v b) *
     (eval v r + (-a)*eval v s + (-t)*eval v u + (-a)*(-t)*eval v b)) := by
  simp only [normPoly, map_mul, map_add, map_sub, map_pow, map_ofNat, ← hv.1, ← hv.2]
  ring

/-- Descent gives an identity on all four sign choices, even when some coincide. -/
theorem descent (P : Poly) :
    ∃ (n : ℕ) (Q : RawHD h d), ∀ (v : InputHD h d) (a t : ℝ), Fits v a t →
    eval v Q = eval v N₀ ^ 4 *
    ((eval v N₀ ^ n * eval (point a t (v (.inl 2))) P) *
     (eval v N₀ ^ n * eval (point (-a) t (v (.inl 2))) P) *
     (eval v N₀ ^ n * eval (point a (-t) (v (.inl 2))) P) *
     (eval v N₀ ^ n * eval (point (-a) (-t) (v (.inl 2))) P)) := by
  obtain ⟨n,r,s,u,b,h⟩ := four_termsD (h:=h) (d:=d) P
  refine ⟨n, normPoly r s u b, ?_⟩
  intro v a t hv
  have ha : Fits v (-a) t := by simpa only [Fits, neg_sq] using hv
  have ht : Fits v a (-t) := by simpa only [Fits, neg_sq] using hv
  have hat : Fits v (-a) (-t) := by simpa only [Fits, neg_sq] using hv
  rw [h v a t hv, h v (-a) t ha, h v a (-t) ht, h v (-a) (-t) hat]
  exact norm_identity v a t hv r s u b


/-- Descent from any finite list of normalized polynomial numerators.
The power r need not be odd. For either sign of the offset we take the product
over the real branches and then over the normalization signs. -/
def lin (r : ℕ) (Q : Poly) : Poly :=
  (X 0)^r * X 2 - eval₂Hom C (fun i : Fin 3 => if i = 2 then 0 else X i) Q

lemma erase_eval (a t z : ℝ) (Q : Poly) :
    eval (point a t z) (eval₂Hom C (fun i : Fin 3 => if i = 2 then 0 else X i) Q) =
      eval (point a t 0) Q := by
  induction Q using MvPolynomial.induction_on with
  | C k => rw [eval₂Hom_C,eval_C,eval_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul]
    have eq : eval₂Hom (C : ℝ →+* Poly) (fun j : Fin 3 => if j = 2 then 0 else X j)
        (X i : Poly) = (if i=2 then 0 else X i) := by
      exact eval₂_X _ _ _
    rw [eq,eval_X]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl <;> simp +decide [point]

lemma lin_eval (r : ℕ) (a t z : ℝ) (Q : Poly) :
    eval (point a t z) (lin r Q) = a^r*z - eval (point a t 0) Q := by
  rw [lin,map_sub,map_mul,map_pow,eval_X,eval_X,erase_eval]
  rfl

def bundle (r : ℕ) (F : ChoicePair → Poly) : Poly :=
  X 0 * ∏ i : ChoicePair, lin r (F i)

lemma nonzero_specialization (r : ℕ) (F : ChoicePair → Poly) :
    ∃ z, eval (point 1 0 z) (bundle r F) ≠ 0 ∧ eval (point (-1) 0 z) (bundle r F) ≠ 0 := by
  obtain ⟨z,hz⟩ := ((Set.finite_range (fun i => eval (point 1 0 0) (F i))).union
    (Set.finite_range (fun i => eval (point (-1) 0 0) (F i) / (-1)^r))).exists_notMem
  refine ⟨z, ?_, ?_⟩
  · rw [bundle,map_mul,eval_X,eval_prod]
    refine mul_ne_zero (show (1:ℝ) ≠ 0 by norm_num) (Finset.prod_ne_zero_iff.mpr ?_)
    intro ij _ h'
    rw [lin_eval,one_pow,one_mul] at h'
    exact hz (Or.inl ⟨ij,(sub_eq_zero.mp h').symm⟩)
  · rw [bundle,map_mul,eval_X,eval_prod]
    refine mul_ne_zero (show (-1:ℝ) ≠ 0 by norm_num) (Finset.prod_ne_zero_iff.mpr ?_)
    intro ij _ h'
    rw [lin_eval] at h'
    have hne : (-1:ℝ)^r ≠ 0 := pow_ne_zero _ (by norm_num)
    exact hz (Or.inr ⟨ij,(div_eq_iff hne).mpr (by linarith)⟩)

def Match (r : ℕ) (F : ChoicePair → Poly) (a t z : ℝ) : Prop :=
  ∃ i, a^r*z = eval (point a t 0) (F i)

lemma vanishes (r : ℕ) (F : ChoicePair → Poly) (a t z : ℝ)
    (he : a ≠ 0 → Match r F a t z) : eval (point a t z) (bundle r F) = 0 := by
  rw [bundle,map_mul,eval_X,eval_prod]
  by_cases ha : a = 0
  · exact mul_eq_zero_of_left ha _
  obtain ⟨i,hi⟩ := he ha
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
    ((lin_eval _ _ _ _ _).trans (sub_eq_zero.mpr hi)))

theorem universal (h d r : ℕ) (F : ChoicePair → Poly) :
    ∃ Q : RawHD h d, Q ≠ 0 ∧ ∀ (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c z : ℝ),
      0 < normAll p q b →
      (0 < aAll p q b → Match r F (aAll p q b) (c/normAll p q b) z ∨
         Match r F (aAll p q b) (-(c/normAll p q b)) z) →
      eval (vec p q b c z) Q = 0 := by
  obtain ⟨n,Q,hQ⟩ := descent (h:=h) (d:=d) (bundle r F)
  refine ⟨Q,?_,?_⟩
  · obtain ⟨z,hp,hm⟩ := nonzero_specialization r F
    let x := vec 1 (0 : Transverse (h+1)) (0 : Transverse d) 0 z
    have hw : eval x N₀ = 1 := by unfold x; rw [eval_N]; norm_num
    have hf : Fits x 1 0 := by
      unfold Fits
      rw [hw]
      unfold x
      rw [eval_P,eval_B]
      norm_num
    have h₀ := hQ x 1 0 hf
    intro he
    rw [he, map_zero, hw, show x (.inl 2) = z from rfl, neg_zero] at h₀
    simp only [one_pow, one_mul] at h₀
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hm) hp) hm) h₀.symm
  · intro p q b c z hw hz
    rw [hQ _ _ _ (vec_fits p q b c z hw),show vec p q b c z (.inl 2) = z from rfl]
    have hp : 0 ≤ aAll p q b := div_nonneg (Real.sqrt_nonneg _) hw.le
    by_cases h' : aAll p q b = 0
    · have h₀ := vanishes r F (aAll p q b) (c/normAll p q b) z (fun hn => (hn h').elim)
      rw [h₀]; simp
    · rcases hz (lt_of_le_of_ne hp (Ne.symm h')) with h₁|h₂
      · rw [vanishes r F _ _ _ (fun _ => h₁)]; simp
      · rw [vanishes r F _ _ _ (fun _ => h₂)]; simp

#print axioms universal
end Arnold1987.AllDims
