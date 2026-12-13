import LowSigned
import HyperFamily
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {S : Type} [TopologicalSpace S] {f g : S → ℝ → ℝ} {a : S → ℝ}
theorem Jets.negative (hf : Jets f) : Jets (fun s x => -f s x) := by
  simpa only [neg_one_mul] using (Jets.const (a:=fun _ : S => (-1:ℝ)) continuous_const).mul hf

theorem Jets.minus (hf : Jets f) (hg : Jets g) : Jets (fun s x => f s x - g s x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.negative

theorem signed_jets (m : ℕ) {u : S → ℤ → ℝ} (hu : Continuous u) :
    Jets (fun s => signedProduct m (u s)) := by
  apply Jets.negative
  suffices hh : ∀ A : Finset (Fin (2*m)), Jets (fun s x =>
      ∏ i ∈ A, Real.sin ((x-u s i)/2)) from hh _
  intro A
  induction A using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Jets.const continuous_const
  | @insert i A hi ih =>
    simp only [Finset.prod_insert hi]
    refine Jets.mul ?_ ih
    have h : Family (fun _ : S => fun x : ℝ => x) := family_fixed contDiff_id
    have k : Family (fun s : S => fun _ : ℝ => u s i) :=
      family_const ((continuous_apply _).comp hu)
    have w : Family (fun s x => Real.sin ((x-u s i)/2)) :=
      (family_fixed (v:=fun x : ℝ => Real.sin (x/2)) (by fun_prop)).comp (h.sub k)
    exact ⟨w.sm,w.cont_jet'⟩

#print axioms signed_jets
end ArnoldHyper
