import TimesLift
import TimesAxis
import FlowSmooth

/-! The two boundary planes have opposite rotation angles. Adding the lifted
displacements makes a genuinely periodic real function. Its maximum and minimum
force the common shift to be zero. -/
noncomputable section
namespace Arnold1996.Sample
open Complex Topology Set
open scoped Real

def clip (x : ℝ) := min hi (max lo x)
theorem clip_mem (x : ℝ) : clip x ∈ Icc lo hi :=
  ⟨le_min lo_lt_hi.le (le_max_left _ _), min_le_left _ _⟩
theorem clip_cont : Continuous clip := continuous_const.min (continuous_const.max continuous_id)

theorem clip_lo : clip lo = lo := by simp [clip, min_eq_right lo_lt_hi.le]
theorem clip_hi : clip hi = hi := by simp [clip, max_eq_right lo_lt_hi.le]

/-- Pull back a conjugacy to the exponential parametrization of the central strip. -/
theorem lift_rev {t : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) (ht : 0 < t) :
    ∃ (L : Space → ℂ) (b k : ℤ), Continuous L ∧
      (∀ x w, L (x,w + turn) = L (x,w) + (b : ℂ)*turn) ∧
      (∀ x w, L (x,(t : ℂ)*lam (clip x) + w) = L (x,w) +
        ((-t : ℝ) : ℂ)*lam (axis H (clip x)) + (k : ℂ)*turn) := by
  let f (p : Space) := (H (clip p.1, cexp p.2)).2
  have hf : Continuous f :=
    (H.continuous.comp ((clip_cont.comp continuous_fst).prodMk
      (continuous_exp.comp continuous_snd))).snd
  obtain ⟨L, hL, he⟩ := log_lift f hf
    (fun p => strip_nonzero h ht (clip_mem p.1) (exp_ne_zero _))
  have hs : Continuous (fun p : Space => L (p.1,p.2 + turn) - L p) :=
    (hL.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hL
  have hse (p : Space) : cexp (L (p.1,p.2 + turn) - L p) = 1 := by
    rw [exp_sub, he, he]
    apply (div_eq_one_iff_eq (strip_nonzero h ht (clip_mem p.1) (exp_ne_zero p.2))).mpr
    have hu : cexp turn = 1 := by
      simpa only [Int.cast_one, one_mul, turn] using (exp_int_mul_two_pi_mul_I 1)
    dsimp [f]
    rw [exp_add, hu, mul_one]
  obtain ⟨b,hb⟩ := exp_const hs hse
  have hlc : Continuous lam := continuous_iff_continuousAt.mpr fun x =>
    (lam_analytic x).continuousAt
  have hfc := clip_cont.comp (continuous_fst : Continuous (Prod.fst : Space → ℝ))
  have hsc : Continuous (fun p : Space => L (p.1, (t : ℂ)*lam (clip p.1) + p.2) -
      (L p + ((-t : ℝ) : ℂ)*lam (axis H (clip p.1)))) :=
    (hL.comp (continuous_fst.prodMk
      ((continuous_const.mul (hlc.comp hfc)).add continuous_snd))).sub
      (hL.add (continuous_const.mul (hlc.comp ((axis_cont H).comp hfc))))
  have hec (p : Space) : cexp (L (p.1,(t : ℂ)*lam (clip p.1) + p.2) -
      (L p + ((-t : ℝ) : ℂ)*lam (axis H (clip p.1)))) = 1 := by
    rw [exp_sub]
    apply (div_eq_one_iff_eq (exp_ne_zero _)).mpr
    rw [exp_add, he, he]
    dsimp [f]
    rw [exp_add, mul_comm (H _).2]
    have hm := congrArg Prod.snd (h (clip p.1,cexp p.2))
    unfold phi at hm
    dsimp only at hm
    rw [(closed_strip h ht (clip_mem p.1)).1] at hm
    exact hm
  obtain ⟨k,hk⟩ := exp_const hsc hec
  exact ⟨L,b,k,hL,fun x w => sub_eq_iff_eq_add'.mp (hb (x,w)),
    fun x w => sub_eq_iff_eq_add'.mp (hk (x,w))⟩

/-- A real periodic function cannot drift at a nonzero constant rate. -/
theorem zero_drift {F : ℝ → ℝ} (hc : Continuous F)
    (hp : Function.Periodic F (2*π)) {s d : ℝ}
    (h : ∀ x, F (x+s) = F x + d) : d = 0 := by
  have hcomp : IsCompact (range F) := by
    rw [← hp.image_Icc (by positivity) 0]
    exact isCompact_Icc.image hc
  obtain ⟨_,⟨⟨x,rfl⟩,hmax⟩⟩ := hcomp.exists_isGreatest (range_nonempty F)
  obtain ⟨_,⟨⟨y,rfl⟩,hmin⟩⟩ := hcomp.exists_isLeast (range_nonempty F)
  have h1 : F (x+s) ≤ F x := hmax (mem_range_self _)
  have h2 : F y ≤ F (y+s) := hmin (mem_range_self _)
  rw [h] at h1 h2
  linarith

theorem sum_displacement {t : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) (ht : 0 < t) :
    ∃ k : ℤ, t * (axis H lo + axis H hi) = 2*(k : ℝ) := by
  obtain ⟨L,b,k,hL,hb,hk⟩ := lift_rev h ht
  let F (y : ℝ) := (L (lo, y*I) + L (hi, -(y*I))).im
  have hc : Continuous F :=
    continuous_im.comp ((hL.comp (continuous_const.prodMk
      (continuous_ofReal.mul continuous_const))).add
      (hL.comp (continuous_const.prodMk (continuous_ofReal.mul continuous_const).neg)))
  have hp : Function.Periodic F (2*π) := by
    intro x
    have hneg : L (hi, -(x*I) - turn) + (b : ℂ)*turn = L (hi, -(x*I)) := by
      rw [← hb, sub_add_cancel]
    have hp' : ((↑(x+2*π) : ℂ)*I) = x*I + turn := by
      unfold turn
      push_cast
      ring
    dsimp [F]
    rw [hp', hb, neg_add, ← sub_eq_add_neg, ← hneg]
    simp only [add_im]
    ring
  have hl : lam lo = (-π : ℝ)*I := by
    rw [lam,lo_root,show 2*π*lo = -π by unfold lo; ring, ofReal_zero, neg_zero, zero_add]
  have hh : lam hi = (π : ℝ)*I := by
    rw [lam,hi_root,show 2*π*hi = π by unfold hi; ring, ofReal_zero, neg_zero, zero_add]
  have hd (x : ℝ) : F (x + -t*π) =
      F x + (2*(k : ℝ) - t*(axis H lo + axis H hi))*(2*π) := by
    have he1 := hk lo (x*I)
    have he2 := hk hi (-(x*I))
    rw [clip_lo,hl] at he1
    rw [clip_hi,hh] at he2
    have h1 : (↑(x + -t*π) : ℂ)*I = (t : ℂ)*((-π : ℝ)*I) + x*I := by push_cast; ring
    have h2 : -((↑(x + -t*π) : ℂ)*I) = (t : ℂ)*((π : ℝ)*I) + -(x*I) := by push_cast; ring
    dsimp [F]
    rw [h2, h1, he1, he2]
    simp only [turn, add_im, lam_im, mul_im, intCast_re, intCast_im, ofReal_im,
      ofReal_re, I_re, I_im, re_ofNat, im_ofNat, mul_re]
    ring
  have hz := zero_drift hc hp hd
  refine ⟨k,?_⟩
  have hz' := (mul_eq_zero.mp hz).resolve_right (by positivity)
  linarith

theorem necessary {t : ℝ} {H : Space ≃ₜ Space} (h : Rev t H) (ht : 0 < t) :
    ∃ q : ℤ, Odd q ∧ ∃ k : ℤ, (q : ℝ) * t = k := by
  obtain ⟨q,hq,hc⟩ := centers h ht
  obtain ⟨k,hk⟩ := sum_displacement h ht
  rw [hc] at hk
  exact ⟨q,hq,k,by linarith⟩

end Arnold1996.Sample
