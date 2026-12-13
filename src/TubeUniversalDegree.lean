import TubeUniversal
import Mathlib.Tactic.LinearCombination

/-! Degree bounds for the algebraic relation after descent to raw coordinates.
Odd powers of the normalizing variable give at most degree four. When the
numerator has a sign symmetry, only two conjugate values are needed. -/
noncomputable section
namespace Arnold1987.AllDims
open MvPolynomial
variable {h d : ℕ}

private abbrev deg (P : RawHD h d) := degreeOf (.inl 2) P

private lemma mulD {P Q : RawHD h d} {m n : ℕ} (h : deg P ≤ m) (k : deg Q ≤ n) :
    deg (P*Q) ≤ m+n :=
  (degreeOf_mul_le _ P Q).trans (Nat.add_le_add h k)

private lemma addD {P Q : RawHD h d} {m n : ℕ} (h : deg P ≤ m) (k : deg Q ≤ n) :
    deg (P+Q) ≤ max m n :=
  (degreeOf_add_le _ P Q).trans (max_le_max h k)

private lemma subD {P Q : RawHD h d} {m n : ℕ} (h : deg P ≤ m) (k : deg Q ≤ n) :
    deg (P-Q) ≤ max m n :=
  (degreeOf_sub_le _ P Q).trans (max_le_max h k)

private lemma sqD {P : RawHD h d} {m : ℕ} (h : deg P ≤ m) : deg (P^2) ≤ 2*m :=
  (degreeOf_pow_le _ P 2).trans (Nat.mul_le_mul_left 2 h)

private lemma xD {i : Idx h d} (hi : Sum.inl 2 ≠ i) : deg (X i) ≤ 0 := by
  simp [deg, degreeOf_X, hi]

private lemma zD : deg (X (Sum.inl 2 : Idx h d)) ≤ 1 := by simp [deg, degreeOf_X]

private lemma pD : deg (P₀ : RawHD h d) ≤ 0 := by
  refine addD (sqD (xD (by simp))) ?_ (n := 0)
  apply (degreeOf_sum_le _ _ _).trans
  exact Finset.sup_le fun i _ => sqD (xD (by simp))

private lemma nD : deg (N₀ : RawHD h d) ≤ 0 := by
  refine addD pD ?_ (n := 0)
  apply (degreeOf_sum_le _ _ _).trans
  exact Finset.sup_le fun i _ => sqD (xD (by simp))

private lemma bD : deg (B₀ : RawHD h d) ≤ 0 := sqD (xD (by simp))
private lemma pwD {P : RawHD h d} (h : deg P ≤ 0) (n : ℕ) : deg (P^n) ≤ 0 :=
  (degreeOf_pow_le _ _ n).trans (by simpa using Nat.mul_le_mul_left n h)

private lemma normD {r s u b : RawHD h d} (hr : deg r ≤ 0) (hs : deg s ≤ 1)
    (hu : deg u ≤ 0) (hb : deg b ≤ 0) : deg (normPoly r s u b) ≤ 4 := by
  have four : deg (4 : RawHD h d) ≤ 0 := by
    rw [show (4 : RawHD h d) = C 4 by rw [map_ofNat], deg, degreeOf_C]
  exact subD (sqD (subD (subD
      (addD (mulD (sqD nD) (sqD hr)) (mulD (mulD nD pD) (sqD hs)))
      (mulD (mulD nD bD) (sqD hu))) (mulD (mulD pD bD) (sqD hb))))
    (mulD (mulD (mulD four nD) pD)
      (sqD (subD (mulD (mulD nD hr) hs) (mulD (mulD bD hu) hb))))

private def zeroed (v : InputHD h d) (i : Idx h d) : ℝ := if i = .inl 2 then 0 else v i

private lemma freeze (Q : RawHD h d) :
    ∃ P : RawHD h d, deg P ≤ 0 ∧ ∀ v : InputHD h d, eval v P = eval (zeroed v) Q := by
  induction Q using MvPolynomial.induction_on with
  | C k => exact ⟨C k, by simp [deg, degreeOf_C], by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp', ep⟩ := hp
    obtain ⟨q', hq', eq⟩ := hq
    exact ⟨p'+q', addD hp' hq', by simp only [map_add, ep, eq, forall_const]⟩
  | mul_X p i hp =>
    obtain ⟨p', hp', ep⟩ := hp
    by_cases hi : i = .inl 2
    · exact ⟨0, by simp [deg], by simp [zeroed, hi]⟩
    · exact ⟨p'*X i, mulD hp' (xD (Ne.symm hi)), by simp [ep, zeroed, hi]⟩

set_option maxHeartbeats 320000 in
private theorem coeffs (l : ℕ) (hl : Odd l) (P : Poly) :
    ∃ (n : ℕ) (r s u b : RawHD h d), deg r ≤ 0 ∧ deg s ≤ 1 ∧ deg u ≤ 0 ∧ deg b ≤ 0 ∧
    ∀ (v : InputHD h d) (a t : ℝ), Fits v a t →
    eval v N₀ ^ n * (a^l*v (.inl 2) - eval (point a t 0) P) =
      eval v r + a*eval v s + t*eval v u + a*t*eval v b := by
  obtain ⟨k,rfl⟩ := hl
  obtain ⟨n,r,s,u,b,H⟩ := four_termsD (h:=h) (d:=d) (lin (2*k+1) P)
  obtain ⟨r',hr,er⟩ := freeze r
  obtain ⟨s',hs,es⟩ := freeze s
  obtain ⟨u',hu,eu⟩ := freeze u
  obtain ⟨b',hb,eb⟩ := freeze b
  refine ⟨n+k,N₀^k*r',N₀^k*s'+N₀^n*P₀^k*X (Sum.inl (2 : Fin 3) : Idx h d),N₀^k*u',N₀^k*b',
    mulD (pwD nD k) hr,addD (mulD (pwD nD k) hs) (mulD (mulD (pwD nD n) (pwD pD k)) zD),
    mulD (pwD nD k) hu,mulD (pwD nD k) hb,?_⟩
  intro v a t hv
  have hv0 : Fits (zeroed v) a t := by
    simpa +decide [Fits, N₀, P₀, B₀, zeroed, eval_sum] using hv
  have hw : eval (zeroed v) N₀ = eval v N₀ := by
    simp +decide [N₀, P₀, zeroed]
  have H' := H (zeroed v) a t hv0
  rw [lin_eval, hw, show zeroed v (.inl 2) = 0 by rfl] at H'
  simp only [map_mul, map_pow, map_add, eval_X, er, es, eu, eb, ← hv.1]
  rw [pow_add, pow_succ, pow_mul, mul_pow]
  linear_combination eval v N₀ ^ k * H'

private lemma test (l : ℕ) (hl : Odd l) (P : Poly) :
    ∃ v : InputHD h d, Fits v 1 0 ∧ eval v N₀ = 1 ∧
    1^l * v (.inl 2) - eval (point 1 0 0) P ≠ 0 ∧
      (-1)^l * v (.inl 2) - eval (point (-1) 0 0) P ≠ 0 := by
  let z := |eval (point 1 0 0) P| + |eval (point (-1) 0 0) P| + 1
  let x := vec 1 (0 : Transverse (h+1)) (0 : Transverse d) 0 z
  have hw : eval x N₀ = 1 := by unfold x; rw [eval_N]; norm_num
  have hf : Fits x 1 0 := by
    unfold Fits
    rw [hw]
    unfold x
    rw [eval_P,eval_B]
    norm_num
  refine ⟨x,hf,hw,?_⟩
  rw [show x (.inl 2) = z from rfl, hl.neg_pow, one_pow, one_mul, neg_mul, one_mul]
  unfold z
  constructor <;> intro he <;>
    linarith [le_abs_self (eval (point 1 0 0) P), neg_le_abs (eval (point (-1) 0 0) P),
      abs_nonneg (eval (point 1 0 0) P), abs_nonneg (eval (point (-1) 0 0) P)]

/-- At the singular normal direction a=0, any volume value is allowed. -/
def Kills (l : ℕ) (P : Poly) (Q : RawHD h d) : Prop :=
  ∀ (v : InputHD h d) (a t : ℝ), Fits v a t →
    (a ≠ 0 → a^l * v (.inl 2) = eval (point a t 0) P) → eval v Q = 0

private lemma include_singular {l k : ℕ} {P : Poly} {Q : RawHD h d}
    (hne : Q ≠ 0) (hd : deg Q ≤ k)
    (kill : ∀ (v : InputHD h d) (a t : ℝ), Fits v a t → a ≠ 0 →
      a^l * v (.inl 2) = eval (point a t 0) P → eval v Q = 0) :
    ∃ Q : RawHD h d, Q ≠ 0 ∧ degreeOf (.inl 2) Q ≤ k ∧ Kills l P Q := by
  have hp : (P₀ : RawHD h d) ≠ 0 := by
    intro he
    have H := eval_P 1 (0 : Transverse (h+1)) (0 : Transverse d) 0 0
    rw [he, map_zero] at H
    norm_num at H
  refine ⟨Q*P₀,mul_ne_zero hne hp,mulD hd pD,?_⟩
  intro v a t hv hen
  rw [map_mul]
  by_cases ha : a = 0
  · rw [← hv.1, ha]
    ring
  · rw [kill v a t hv ha (hen ha),zero_mul]

theorem quartic (h d l : ℕ) (hl : Odd l) (P : Poly) :
    ∃ Q : RawHD h d, Q ≠ 0 ∧ degreeOf (.inl 2) Q ≤ 4 ∧ Kills l P Q := by
  obtain ⟨n,r,s,u,b,hr,hs,hu,hb,H⟩ := coeffs (h:=h) (d:=d) l hl P
  refine include_singular (Q := normPoly r s u b) ?_ (normD hr hs hu hb) ?_
  · obtain ⟨v,hv,hw,hp,hm⟩ := test (h:=h) (d:=d) l hl P
    have hv' : Fits v (-1) 0 := by simpa only [Fits, neg_sq] using hv
    have H' := norm_identity v 1 0 hv r s u b
    rw [neg_zero, ← H v 1 0 hv, ← H v (-1) 0 hv', hw] at H'
    intro he
    rw [he, map_zero] at H'
    simp only [one_pow, one_mul] at H' hp
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hm) hp) hm) H'.symm
  · intro v a t hv _ hz
    rw [norm_identity v a t hv, ← H v a t hv, hz, sub_self]
    simp

theorem quad (h d l : ℕ) (hl : Odd l) (P : Poly) (kind : Bool)
    (odd : ∀ a t : ℝ, eval (point (-a) (if kind then -t else t) 0) P =
      -eval (point a t 0) P) :
    ∃ Q : RawHD h d, Q ≠ 0 ∧ degreeOf (.inl 2) Q ≤ 2 ∧ Kills l P Q := by
  obtain ⟨n,r,s,u,b,hr,hs,hu,hb,H⟩ := coeffs (h:=h) (d:=d) l hl P
  have nonzero : ∃ v, eval v P₀ = 1 ∧ eval v N₀ = 1 ∧ eval v B₀ = 0 ∧ eval v s ≠ 0 := by
    obtain ⟨v,hv,hw,hp,hm⟩ := test (h:=h) (d:=d) l hl P
    have hv' : Fits v (-1) 0 := by simpa only [Fits, neg_sq] using hv
    have h₁ := H v 1 0 hv
    have h₂ := H v (-1) 0 hv'
    have hodd := odd 1 0
    simp only [neg_zero, ite_self] at hodd
    rw [hodd, hw, hl.neg_pow] at h₂
    rw [hw] at h₁
    refine ⟨v, by rw [← hv.1, hw]; norm_num, hw, by rw [← hv.2]; ring, ?_⟩
    intro hz
    apply hp
    simp only [one_pow] at h₁ h₂ ⊢
    linarith
  obtain ⟨v,hU,hW,hB,hN⟩ := nonzero
  cases kind
  · refine include_singular (Q := N₀*s^2 - B₀*b^2)
      ?_ (subD (mulD nD (sqD hs)) (mulD bD (sqD hb))) ?_
    · intro he
      have hh := congrArg (eval v) he
      simp [hW,hB,hN] at hh
    · intro w a t hw ha hz
      have hw' : Fits w (-a) t := by simpa only [Fits, neg_sq] using hw
      have h₁ := H w a t hw
      have h₂ := H w (-a) t hw'
      have hodd := odd a t
      simp only [Bool.false_eq_true, if_false] at hodd
      rw [hodd, hl.neg_pow, ← hz] at h₂
      rw [← hz] at h₁
      have hsb : eval w s = -t*eval w b := by
        apply mul_left_cancel₀ ha
        linear_combination h₂ / 2 - h₁ / 2
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hw.2, hsb]
      ring
  · refine include_singular (Q := P₀*s^2 - B₀*u^2)
      ?_ (subD (mulD pD (sqD hs)) (mulD bD (sqD hu))) ?_
    · intro he
      have hh := congrArg (eval v) he
      simp [hU,hB,hN] at hh
    · intro w a t hw _ hz
      have hw' : Fits w (-a) (-t) := by simpa only [Fits, neg_sq] using hw
      have h₁ := H w a t hw
      have h₂ := H w (-a) (-t) hw'
      have hodd := odd a t
      simp only [if_true] at hodd
      rw [hodd, hl.neg_pow, ← hz] at h₂
      rw [← hz] at h₁
      have hsu : a*eval w s = -t*eval w u := by
        linear_combination h₂ / 2 - h₁ / 2
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hw.1, ← hw.2]
      linear_combination eval w N₀ * (a*eval w s - t*eval w u) * hsu

#print axioms quartic
#print axioms quad

end Arnold1987.AllDims
