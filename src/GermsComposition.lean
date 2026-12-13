import GermsTaylor
/-! Proof that the Taylor map intertwines ordinary composition and formal
substitution. The inner function must fix zero. -/
set_option maxHeartbeats 850000
noncomputable section
namespace ArnoldGerms
open PowerSeries Filter Topology Finset Function

variable {f g : Fn}

theorem slope_analytic (hf : Anal f) : Anal (dslope f 0) := by
  obtain ⟨_,hp⟩ := hf
  exact hp.has_fpower_series_dslope_fslope.analyticAt

theorem tay_rec (hf : Anal f) (hg : Anal g) (hz : g 0 = 0) :
    tay (f ∘ g) = C (f 0) + tay g * tay (dslope f 0 ∘ g) := by
  have he : f ∘ g = (fun _ => f 0) + g * (dslope f 0 ∘ g) := by
    funext z
    have e := sub_smul_dslope f 0 (g z)
    rw [sub_zero,smul_eq_mul] at e
    simp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply]
    rw [e]
    ring
  have hdf : AnalyticAt ℂ (dslope f 0) (g 0) := hz.symm ▸ slope_analytic hf
  have ha := hdf.comp hg
  rw [he,tay_add analyticAt_const (hg.mul ha),tay_const,tay_mul hg ha]

theorem tay_expand (hf : Anal f) :
    tay f = C (f 0) + X * tay (dslope f 0) := by
  simpa only [Function.comp_id,tay_id] using tay_rec hf (g := id) analyticAt_id rfl

theorem comp_C (a : ℂ) {x : S} (hx : Fix x) : comp (C a) x = C a := by
  ext n
  rw [comp,coeff_subst' hx.sub,finsum_eq_single _ 0]
  · rw [coeff_zero_C,pow_zero,coeff_one,coeff_C,smul_eq_mul]
    split <;> simp
  intro i hi
  rw [coeff_ne_zero_C hi,zero_smul]

theorem comp_rec (hf : Anal f) (hg : Fix (tay g)) :
    comp (tay f) (tay g) = C (f 0) + tay g * comp (tay (dslope f 0)) (tay g) := by
  rw [tay_expand hf]
  have ha : comp (C (f 0)+X*tay (dslope f 0)) (tay g) =
      comp (C (f 0)) (tay g) + comp X (tay g) * comp (tay (dslope f 0)) (tay g) := by
    unfold comp
    rw [PowerSeries.subst_add hg.sub,PowerSeries.subst_mul hg.sub]
  rw [ha,comp_C _ hg,comp_X_left hg]

theorem tay_comp (hf : Anal f) (hg : Anal g) (hz : g 0 = 0) :
    tay (f ∘ g) = comp (tay f) (tay g) := by
  have hgz : Fix (tay g) := (tay_zero g).trans hz
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rw [tay_rec hf hg hz, comp_rec hf hgz, map_add, map_add,
      coeff_mul, coeff_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hij : i.1 + i.2 = n := mem_antidiagonal.mp hi
    by_cases h : i.1 = 0
    · rw [h, coeff_zero_eq_constantCoeff_apply, show constantCoeff (tay g) = 0 from hgz,
        zero_mul,zero_mul]
    · rw [ih _ (show i.2 < n by omega) (slope_analytic hf)]

/-- Ordinary composition, with exactly the same word convention as evaluate. -/
def wordFun (letters : Bool → Fn) : Word → Fn
  | [] => id
  | a :: w => letters a ∘ wordFun letters w

theorem bridge {L : Bool → Fn} (h : ∀ a, Anal (L a) ∧ L a 0 = 0) (w : Word) :
    Anal (wordFun L w) ∧ wordFun L w 0 = 0 ∧
    tay (wordFun L w) = evaluate (fun a => tay (L a)) w := by
  induction w with
  | nil => exact ⟨analyticAt_id,rfl,tay_id⟩
  | cons a w ih =>
    have ha : AnalyticAt ℂ (L a) (wordFun L w 0) := by rw [ih.2.1]; exact (h a).1
    refine ⟨ha.comp ih.1, ?_, ?_⟩
    · rw [wordFun,Function.comp_apply,ih.2.1,(h a).2]
    · rw [wordFun,tay_comp (h a).1 ih.1 ih.2.1, ih.2.2, evaluate]

theorem displacement {L : Bool → Fn} (h : ∀ a, Anal (L a) ∧ L a 0 = 0) (w : Word) :
    analyticOrderAt (wordFun L w - id) 0 =
      order (evaluate (fun a => tay (L a)) w - X) := by
  obtain ⟨ha,_,he⟩ := bridge h w
  rw [tay_order (ha.sub analyticAt_id),tay_sub ha analyticAt_id,tay_id,he]

#print axioms displacement
end ArnoldGerms
