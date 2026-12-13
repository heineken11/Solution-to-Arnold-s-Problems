import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Analytic.Constructions

/-! # Analyticity and first variation of a parameter-dependent iteration -/
noncomputable section
namespace ArnoldGerms.Disk
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def iteration (F : E × E → E) : ℕ → E → E
  | 0, x => x
  | n+1, x => F (x,iteration F n x)

variable {F : E × E → E} {a : E}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem iteration_fixed (h : F (a,a) = a) (n : ℕ) : iteration F n a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteration,ih,h]

theorem iteration_analytic (h : F (a,a) = a) (hf : AnalyticAt ℂ F (a,a)) (n : ℕ) :
    AnalyticAt ℂ (iteration F n) a := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    have h' : AnalyticAt ℂ F (a,iteration F n a) := by rw [iteration_fixed h]; exact hf
    exact h'.comp (f:=fun x => (x,iteration F n x)) (analyticAt_id.prod ih)

theorem iteration_deriv (h : F (a,a) = a) (hf : AnalyticAt ℂ F (a,a))
    (hd : ∀ p : E × E, fderiv ℂ F (a,a) p = p.2 + F (p.1,a)) (n : ℕ) (v : E) :
    fderiv ℂ (iteration F n) a v = v + n • F (v,a) := by
  induction n with
  | zero =>
    change fderiv ℂ id a v = _
    simp
  | succ n ih =>
    have h' : AnalyticAt ℂ F (a,iteration F n a) := by rw [iteration_fixed h]; exact hf
    have hg := (hasFDerivAt_id (𝕜:=ℂ) a).prodMk
      (iteration_analytic h hf n).differentiableAt.hasFDerivAt
    have hc := (h'.differentiableAt.hasFDerivAt.comp a hg).fderiv
    change fderiv ℂ (F ∘ fun x => (id x,iteration F n x)) a v = _
    rw [hc]
    change fderiv ℂ F (a,iteration F n a) (v, fderiv ℂ (iteration F n) a v) = _
    rw [iteration_fixed h,hd]
    simp only [ih,add_smul,one_smul,add_assoc]

#print axioms iteration_deriv
end ArnoldGerms.Disk
