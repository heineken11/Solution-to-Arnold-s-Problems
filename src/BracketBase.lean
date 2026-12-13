import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The infinitesimal question of 1992–5
Actual complex analytic germs represented by functions on a neighbourhood of zero.
The bracket uses the derivative of the coefficient of a vector field on the line. -/
noncomputable section
namespace ArnoldBracket
open Filter Topology

abbrev FieldFn := ℂ → ℂ

def br (f g : FieldFn) : FieldFn := fun z => f z * deriv g z - g z * deriv f z

def mono (c : ℂ) (s : ℕ) : FieldFn := fun z => c * z^(s+1)

theorem mono_an (c : ℂ) (s : ℕ) : AnalyticAt ℂ (mono c s) 0 :=
  analyticAt_const.fun_mul (analyticAt_id.fun_pow _)

lemma mono_der (c : ℂ) (s : ℕ) (z : ℂ) :
    HasDerivAt (mono c s) (c * ((s:ℂ)+1) * z^s) z := by
  convert ((hasDerivAt_id' z).fun_pow (s+1)).const_mul c using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
  ring

lemma mono_br (a b : ℂ) (s k : ℕ) :
    br (mono a s) (mono b k) = mono (a*b*((k:ℂ)-s)) (s+k) := by
  ext z
  rw [br, (mono_der _ _ _).deriv, (mono_der _ _ _).deriv]
  simp only [mono,pow_add,pow_one]
  ring

def Holds (k : ℕ) (f : FieldFn) : Prop :=
  ∃ g : FieldFn, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝 0] fun z => z^(k+1) * g z

lemma Holds.an {k : ℕ} {f : FieldFn} (h : Holds k f) : AnalyticAt ℂ f 0 := by
  obtain ⟨g,hg,he⟩ := h
  exact ((analyticAt_id.fun_pow (k+1)).fun_mul hg).congr he.symm

lemma Holds.bracket {k : ℕ} {f : FieldFn} (h : Holds k f) (s : ℕ) (a : ℂ) :
    Holds (k+s) (br (mono a s) f) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun z => a*(((k:ℂ)-s)*g z + z*deriv g z),
    analyticAt_const.fun_mul ((analyticAt_const.fun_mul hg).fun_add
      (analyticAt_id.fun_mul hg.deriv)), ?_⟩
  filter_upwards [he, he.deriv, hg.eventually_analyticAt] with z hz hd hgz
  rw [br,hz,hd,(mono_der _ _ _).deriv,
    (((hasDerivAt_id' z).fun_pow (k+1)).fun_mul hgz.differentiableAt.hasDerivAt).deriv]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mono,pow_add,pow_one]
  ring

/-- Each tail has the indicated divisibility, and splitting off its first
monomial leaves the next tail on a neighborhood of the origin. -/
structure Tails (m : ℕ → ℕ) (j S : ℕ) (F : ℕ → FieldFn) : Prop where
  vanish : ∀ i ≥ j, Holds (m i + S) (F i)
  split : ∀ i ≥ j, ∃ c : ℂ, c ≠ 0 ∧ F i =ᶠ[𝓝 0] mono c (m i + S) + F (i+1)

variable {m : ℕ → ℕ} {j S : ℕ} {F : ℕ → FieldFn}

lemma Tails.order (h : Tails m j S F) (hm : StrictMono m) :
    analyticOrderAt (F j) 0 = ↑(m j + S + 1) := by
  obtain ⟨c,hc,he⟩ := h.split j le_rfl
  obtain ⟨g,hg,hz⟩ := h.vanish (j+1) (by omega)
  let d := m (j+1) - m j
  have hd : 0 < d := Nat.sub_pos_of_lt (hm (Nat.lt_succ_self _))
  apply (h.vanish j le_rfl).an.analyticOrderAt_eq_natCast.mpr
  refine ⟨fun z => c + z^d * g z, analyticAt_const.fun_add ((analyticAt_id.fun_pow d).fun_mul hg), ?_, ?_⟩
  · simpa [zero_pow hd.ne'] using hc
  · filter_upwards [he,hz] with z heq htail
    rw [heq,Pi.add_apply,htail,smul_eq_mul,sub_zero]
    have hh : m (j+1) + S + 1 = m j + S + 1 + d := by unfold d; omega
    rw [hh,pow_add _ _ d,mono]
    ring

lemma br_tail {f g : FieldFn} {b : ℂ} {k : ℕ}
    (h : f =ᶠ[𝓝 0] mono b k + g) (hg : AnalyticAt ℂ g 0) (a : ℂ) (s : ℕ) :
    br (mono a s) f =ᶠ[𝓝 0] mono (a*b*((k:ℂ)-s)) (s+k) + br (mono a s) g := by
  rw [← mono_br]
  filter_upwards [h,h.deriv,hg.eventually_analyticAt] with z he hd hz
  simp only [Pi.add_apply,br,he,hd,
    ((mono_der b k z).add hz.differentiableAt.hasDerivAt).deriv,
    (mono_der b k z).deriv]
  ring

lemma Tails.next (h : Tails m j S F) (hm : StrictMono m) {a : ℂ} (ha : a ≠ 0) :
    Tails m (j+1) (S+(m j+S)) (fun i => br (mono a (m j+S)) (F i)) := by
  constructor
  · intro i hi
    rw [← Nat.add_assoc]
    exact (h.vanish i (by omega)).bracket _ _
  · intro i hi
    obtain ⟨c,hc,he⟩ := h.split i (by omega)
    have hne : ((m i + S : ℕ) : ℂ) ≠ ((m j + S : ℕ) : ℂ) :=
      Nat.cast_injective.ne (by have := hm (show j < i by omega); omega)
    refine ⟨_, mul_ne_zero (mul_ne_zero ha hc) (sub_ne_zero.mpr hne), ?_⟩
    rw [show m i + (S+(m j+S)) = m j+S+(m i+S) by omega]
    exact br_tail he (h.vanish (i+1) (by omega)).an _ _

lemma Tails.kill (h : Tails m j S F) (a : ℂ) :
    br (mono a (m j+S)) (F j) =ᶠ[𝓝 0] br (mono a (m j+S)) (F (j+1)) := by
  obtain ⟨c,_,he⟩ := h.split j le_rfl
  have ht := br_tail he (h.vanish (j+1) (by omega)).an a (m j+S)
  filter_upwards [ht] with z hz
  simpa [mono] using hz
end ArnoldBracket
