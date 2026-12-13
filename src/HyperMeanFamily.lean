import HyperMeanAlign

/-! Continuity of the correction and deformation in the smooth topology. -/
noncomputable section
namespace ArnoldHyper.MeanAlign
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff
open Deform (sqR speed logR sqR_pos speed_fam logR_fam sqR_fam fc)
variable {D : ℝ} {X : Type} [TopologicalSpace X] {f : X → ℝ → ℝ} {t : X → ℝ}

theorem profile_fam (hf : Family f) (hy : ∀ x, Hyper D (f x)) :
    Family (fun x => profile D (f x)) :=
  (((fc D).mul hf).mul ((fc D).mul hf)).mul
    ((sqR_fam D hf).inv (fun x y => (sqR_pos (hy x) y).ne'))

theorem slope_fam (hD : 1 < D) (hf : Family f) (hy : ∀ x, Hyper D (f x)) (c : ℝ) :
    Family (fun x => slope D c (f x)) :=
  ((family_fixed (ExpModel.W_smooth hD c)).comp (profile_fam hf hy)).mul (speed_fam hD hf hy)

theorem aim_fam (hD : 1 < D) (hf : Family f) (hy : ∀ x, Hyper D (f x)) (c : ℝ) :
    Family (fun x => aim D c (f x)) :=
  ((fc (D/2)).mul ((family_fixed
    (ExpModel.prim_smooth (ExpModel.slope_smooth hD c))).comp (profile_fam hf hy))).sub (fc _)

theorem corr_cont (hD : 1 < D) (hf : Family f) (hy : ∀ x, Hyper D (f x)) (c p : ℝ) :
    Continuous (fun x => corr D c p (f x)) := by
  have hh := (((family_fixed contDiff_id).sub (slope_fam hD hf hy c).integral).mul
    (speed_fam hD hf hy)).integral
  exact (hh.cont.comp (continuous_id.prodMk (continuous_const (y := 2*π)))).div_const _

theorem coord_fam (hD : 1 < D) (hf : Family f) (hy : ∀ x, Hyper D (f x))
    (ht : Continuous t) (c p : ℝ) :
    Family (fun x => coord D c p (t x) (f x)) :=
  ((family_const (continuous_const.sub ht)).mul (family_fixed contDiff_id)).add
    ((family_const ht).mul ((slope_fam hD hf hy c).integral.add
      (family_const (corr_cont hD hf hy c p))))

theorem value_fam (hD : 1 < D) (hf : Family f) (hy : ∀ x, Hyper D (f x))
    (ht : Continuous t) (c : ℝ) :
    Family (fun x => value D c (t x) (f x)) :=
  hf.mul ((family_const ht).mul ((aim_fam hD hf hy c).sub (logR_fam hf hy))).exp

end ArnoldHyper.MeanAlign
