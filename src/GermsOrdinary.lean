import GermsFlow
import GermsSolve

/-! Literal holomorphic letters, rotation of a word, and the leading
coefficient of the time-t monomial flow. -/
noncomputable section
namespace ArnoldGerms.Ordinary
open PowerSeries Filter Topology
set_option maxHeartbeats 850000

def letters (f : Fn) : Bool → Fn
  | true => fun z => b * z
  | false => fun z => f (b⁻¹ * z)

def W (f : Fn) (t : Word) : Fn := wordFun (letters f) (word t)

lemma append (f : Fn) (u v : Word) (z : ℂ) :
    wordFun (letters f) (u ++ v) z =
      wordFun (letters f) u (wordFun (letters f) v z) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append,wordFun,Function.comp_apply,ih]

lemma shifted (f : Fn) (t : Word) :
    wordFun (letters f) (true::t) = Flow.conjugate (W f t) := by
  funext z
  rw [Flow.conjugate,W,word,append]
  change b * wordFun (letters f) t z = b * wordFun (letters f) t (b * (b⁻¹ * z))
  rw [mul_inv_cancel_left₀ b0]

lemma copies_apply (f : Fn) (u : Word) (k : ℕ) (z : ℂ) :
    wordFun (letters f) (copies u k) z = (wordFun (letters f) u)^[k] z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,append,ih,Function.iterate_succ_apply']

lemma next_psi (f : Fn) (t : Word) (d : ℕ) :
    W f (next t d) = Flow.psi d (W f t) := by
  funext z
  rw [W,next_word,append,copies_apply,shifted]
  rfl

lemma first (f : Fn) : W f [false] = f := by
  funext z
  change f (b⁻¹ * (b*z)) = f z
  rw [inv_mul_cancel_left₀ b0]

lemma linear_tay (c : ℂ) : tay (fun z => c*z) = c • X := by
  change tay ((fun _ => c) * id) = _
  rw [tay_mul analyticAt_const analyticAt_id,tay_const,tay_id]
  exact (PowerSeries.smul_eq_C_mul _ _).symm

variable {f g : Fn}

lemma good_generators (hf : Anal f) (hz : f 0 = 0) (a : Bool) :
    Anal (letters f a) ∧ letters f a 0 = 0 := by
  cases a
  · have hm : Anal (fun z => b⁻¹ * z) := analyticAt_const.mul analyticAt_id
    have hh : AnalyticAt ℂ f (b⁻¹ * 0) := by simpa using hf
    exact ⟨hh.comp hm, by simp [letters,hz]⟩
  · exact ⟨analyticAt_const.mul analyticAt_id, by simp [letters]⟩

lemma letter_series (hf : Anal f) : (fun a => tay (letters f a)) = generators (tay f) := by
  funext a
  cases a
  · change tay (f ∘ fun z => b⁻¹ * z) = _
    rw [tay_comp hf (show Anal (fun z => b⁻¹ * z) from analyticAt_const.mul analyticAt_id)
      (by simp),linear_tay]
    rfl
  · exact linear_tay _

lemma holomorphic (hf : Anal f) (hz : f 0 = 0) (t : Word) :
    Anal (W f t) ∧ W f t 0 = 0 ∧ tay (W f t) = base (tay f) t := by
  have he := bridge (good_generators hf hz) (word t)
  rw [letter_series hf] at he
  exact he

lemma germ_eq (hf : Anal f) (hg : Anal g) : (∀ᶠ z in 𝓝 0, f z = g z) ↔ tay f = tay g := by
  have ha := hf.sub hg
  rw [← sub_eq_zero,← tay_sub hf hg,← order_eq_top,← tay_order ha,
    analyticOrderAt_eq_top]
  simp only [Pi.sub_apply,sub_eq_zero]

lemma psi_taylor (hf : Anal f) (hz : f 0 = 0) (d : ℕ) :
    Anal (Flow.psi d f) ∧ tay (Flow.psi d f) = base (tay f) (next [false] d) := by
  have h := holomorphic hf hz (next [false] d)
  rw [next_psi,first] at h
  exact ⟨h.1,h.2.2⟩

lemma power_tay (d : ℕ) : tay (fun z => z^d) = X^d := by
  induction d with
  | zero => simp [tay_const]
  | succ d ih =>
    have hh : (fun z : ℂ => z^(d+1)) = (fun z => z^d) * id := funext fun _ => pow_succ _ _
    rw [hh,tay_mul (show Anal (fun z : ℂ => z^d) from analyticAt_id.pow d) analyticAt_id,ih,tay_id,pow_succ]

lemma flow_jet {d : ℕ} (hd : d ≠ 0) (t : ℂ) :
    Same (d+1) (tay (Flow.P d t)) X ∧ coeff (d+1) (tay (Flow.P d t)) = t := by
  let R : Fn := fun x => (1 - (d:ℂ)*t*x)^(-(d:ℂ)⁻¹)
  have hc : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h0 : (1:ℂ) - (d:ℂ)*t*0 ∈ Complex.slitPlane := by simp
  have hf : HasDerivAt (fun x : ℂ => 1 - (d:ℂ)*t*x) (-((d:ℂ)*t)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).const_mul ((d:ℂ)*t)).const_sub 1)
  have he : HasDerivAt R t 0 := by
    convert hf.cpow_const (c := -(d:ℂ)⁻¹) h0 using 1
    simp
    field_simp
  have hR : Anal R := (show Anal (fun x : ℂ => 1 - (d:ℂ)*t*x) from
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const h0
  let u : Fn := dslope R 0 ∘ (fun z : ℂ => z^d)
  have hp : tay (Flow.P d t) = X + X^(d+1) * tay u := by
    change tay (id * Flow.unitFactor d t) = _
    rw [tay_mul analyticAt_id (Flow.unit_analytic hd t),tay_id]
    change X * tay (R ∘ (fun z : ℂ => z^d)) = _
    rw [tay_rec hR (show Anal (fun z : ℂ => z^d) from analyticAt_id.pow d) (zero_pow hd),
      power_tay,show R 0 = 1 by simp [R],map_one,mul_add,mul_one,← mul_assoc,← pow_succ']
  rw [hp]
  constructor
  · intro i hi
    rw [map_add,coeff_X_pow_mul',if_neg (not_le.mpr hi),add_zero]
  · have hn : d+1 ≠ 1 := by omega
    rw [map_add,coeff_X,if_neg hn,zero_add,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply,tay_zero]
    simp [u,zero_pow hd,dslope_same,he.deriv]

#print axioms next_psi
#print axioms flow_jet
end ArnoldGerms.Ordinary
