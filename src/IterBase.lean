import GeneralTubeAllVolume
import Mathlib.Algebra.MvPolynomial.Funext

/-! Families built by real arithmetic, square roots and comparisons. -/
noncomputable section
namespace Arnold1987.Iter
variable {X : Type} {A : (X → ℝ) → Prop}

inductive Built (A : (X → ℝ) → Prop) : (X → ℝ) → Prop where
  | atom {f} (h : A f) : Built A f
  | const (c : ℝ) : Built A (fun _ => c)
  | add {f g} (hf : Built A f) (hg : Built A g) : Built A (fun x => f x + g x)
  | mul {f g} (hf : Built A f) (hg : Built A g) : Built A (fun x => f x * g x)
  | inv {f} (hf : Built A f) : Built A (fun x => (f x)⁻¹)
  | sqrt {f} (hf : Built A f) : Built A (fun x => Real.sqrt (f x))
  | cond {p f g} (hp : Built A p) (hf : Built A f) (hg : Built A g) :
    Built A (fun x => if 0 < p x then f x else g x)

variable {f g : X → ℝ}
lemma Built.neg (hf : Built A f) : Built A (fun x => -f x) := by
  simpa using (Built.const (-1)).mul hf
lemma Built.sub (hf : Built A f) (hg : Built A g) : Built A (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma Built.div (hf : Built A f) (hg : Built A g) : Built A (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv
lemma Built.pow (hf : Built A f) (n : ℕ) : Built A (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using (Built.const (A:=A) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

def coords {ι : Type} (f : (ι → ℝ) → ℝ) := ∃ i : ι, f = fun x => x i
