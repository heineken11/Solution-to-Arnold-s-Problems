import HyperbolicSpace
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # Hyperbolic homogeneous functions at degrees below one

Sign and winding arguments in the smooth angular model.
-/
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper

variable {D : ℝ} {F : ℝ → ℝ} {p : ℝ} {A L : ℝ → ℝ}

theorem no_zero_degree (h : Hyper 0 F) : False := by
  obtain ⟨x, _, hx⟩ := exists_deriv_eq_zero (f := F)
    (show (0:ℝ) < 2*π by positivity) h.sm.continuous.continuousOn
    (by simpa only [zero_add] using (h.per 0).symm)
  simpa [det, hx] using h.neg x

theorem no_one_degree (h : Hyper 1 F) : False := by
  simpa [det] using h.neg 0

/-- If every passage through a given height has positive derivative, then
the graph stays above that height after the first passage. -/
theorem crossing_pos {f : ℝ → ℝ} (hc : ContDiff ℝ ∞ f) {x y : ℝ} (hxy : x < y)
    (hd : ∀ t, f t = f x → 0 < deriv f t) : f x < f y := by
  have hs (t) (ht : f t = f x) : ∀ᶠ u in 𝓝[≠] t, 0 < slope f t u :=
    (hasDerivAt_iff_tendsto_slope.mp (diff hc t)).eventually (eventually_gt_nhds (hd t ht))
  have hr : ∀ᶠ u in 𝓝[>] x, x < u ∧ u < y ∧ f x < f u := by
    filter_upwards [nhdsGT_le_nhdsNE x (hs x rfl), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds hxy)] with u hu hx hy
    change x < u at hx
    rw [slope_def_field, div_pos_iff] at hu
    exact ⟨hx,hy,sub_pos.mp (hu.resolve_right (fun k => by linarith [k.2])).1⟩
  obtain ⟨u,_,huy,hu⟩ := hr.exists
  by_contra! h
  have hz : (Icc u y ∩ {v | f v = f x}).Nonempty := by
    obtain ⟨z,hz,hf⟩ := intermediate_value_Icc' huy.le hc.continuous.continuousOn
      (show f x ∈ Icc (f y) (f u) from ⟨h,hu.le⟩)
    exact ⟨z,hz,hf⟩
  obtain ⟨z,⟨⟨huz,hzy⟩,hf⟩,hm⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hc.continuous continuous_const)).exists_isLeast hz
  change f z = f x at hf
  have huz' : u < z := huz.lt_of_ne (by intro he; rw [he, hf] at hu; exact hu.false)
  have hl : ∀ᶠ v in 𝓝[<] z, u < v ∧ v < z ∧ f v < f x := by
    filter_upwards [nhdsLT_le_nhdsNE z (hs z hf), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_gt_nhds huz')] with v hv hvz huv
    change v < z at hvz
    rw [slope_def_field, div_pos_iff] at hv
    have := (hv.resolve_left (fun k => by linarith [k.2])).1
    exact ⟨huv,hvz,by linarith⟩
  obtain ⟨v,huv,hvz,hv⟩ := hl.exists
  obtain ⟨w,⟨huw,hwv⟩,hw⟩ := intermediate_value_Icc' huv.le hc.continuous.continuousOn
    (show f x ∈ Icc (f v) (f u) from ⟨hv.le,hu.le⟩)
  exact (not_lt.mpr (hm (show w ∈ Icc u y ∩ {t | f t = f x} from
    ⟨⟨huw,hwv.trans (hvz.le.trans hzy)⟩,hw⟩))) (hwv.trans_lt hvz)

theorem Phase.deriv_at_sin_zero (h : Phase D F p A L) (hf : Hyper D F)
    {x : ℝ} (hx : Real.sin (A x) = 0) : deriv A x = D := by
  have he := h.eqn hf.sm x
  rw [hx] at he
  rcases Real.sin_eq_zero_iff_cos_eq.mp hx with k | k <;> rw [k] at he <;> linarith

theorem Phase.slow (h : Phase D F p A L) (hf : Hyper D F)
    (hD : D < 1) (x : ℝ) : deriv A x < 1 := by
  have hn := hf.neg x
  rw [h.det_formula hf.sm] at hn
  by_contra! he
  exact hn.not_ge (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hD.le) (sq_nonneg _))
    (sub_nonpos.mpr he))

theorem Phase.short_period (h : Phase D F p A L) (hf : Hyper D F)
    (hD : D < 1) : p < 2*π := by
  have hinc : StrictMono (fun x => x - A x) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [((hasDerivAt_id' x).fun_sub (diff h.smA x)).deriv]
    exact sub_pos.mpr (h.slow hf hD x)
  have := hinc (show 0 < 2*π by positivity)
  have hx := h.step 0
  rw [zero_add] at hx
  linarith

theorem Hyper.low_turn (h : Hyper D F) (hD : D < 1) : turn D F ≤ 0 := by
  obtain ⟨_,_,hp⟩ := h.phase
  obtain ⟨m,hm⟩ := turn_integral h
  have he := hp.short_period h hD
  rw [hm] at he ⊢
  have hi : (m:ℝ) < 1 := (mul_lt_iff_lt_one_left (by positivity : 0 < 2*π)).mp he
  have hm' : m < 1 := by exact_mod_cast hi
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show m ≤ 0 by omega)) (by positivity)

theorem Hyper.at_root (h : Hyper D F) (hp : Phase D F p A L)
    {x : ℝ} (hx : F x = 0) : ∀ t, A t = A x → deriv A t = D := by
  have he := hp.sin x
  rw [hx, mul_zero] at he
  have hs := (mul_eq_zero.mp he.symm).resolve_left (Real.exp_ne_zero _)
  exact fun t ht => hp.deriv_at_sin_zero h (ht.symm ▸ hs)

theorem Hyper.no_root (h : Hyper D F) (hd : 0 < D) (hD : D < 1) (x : ℝ) :
    F x ≠ 0 := by
  intro hx
  obtain ⟨A,L,hp⟩ := h.phase
  have hc := crossing_pos hp.smA (show x < x+2*π by linarith [Real.pi_pos])
    (fun t ht => by rw [h.at_root hp hx t ht]; exact hd)
  rw [hp.step x] at hc
  linarith [h.low_turn hD]

theorem Hyper.turn_negative (h : Hyper D F) (hd : D < 0) {x : ℝ} (hx : F x = 0) :
    turn D F < 0 := by
  obtain ⟨A,L,hp⟩ := h.phase
  have hc := crossing_pos hp.smA.neg (show x < x+2*π by linarith [Real.pi_pos]) (by
    intro t ht
    have he : A t = A x := neg_injective ht
    change 0 < deriv (-A) t
    rw [deriv.neg, h.at_root hp hx t he]
    exact neg_pos.mpr hd)
  simp only [hp.step] at hc
  linarith

theorem sign_dichotomy (hc : Continuous F) (hn : ∀ x, F x ≠ 0) :
    (∀ x, 0 < F x) ∨ ∀ x, F x < 0 := by
  by_contra! hh
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hh
  obtain ⟨z,_,hz⟩ := isPreconnected_univ.intermediate_value
    (mem_univ x) (mem_univ y) hc.continuousOn (show (0:ℝ) ∈ Icc (F x) (F y) from ⟨hx,hy⟩)
  exact hn z hz

theorem Hyper.low_sign (h : Hyper D F) (hd : 0 < D) (hD : D < 1) :
    (∀ x, 0 < F x) ∨ ∀ x, F x < 0 :=
  sign_dichotomy h.sm.continuous (h.no_root hd hD)

#print axioms Hyper.low_sign
#print axioms Hyper.turn_negative
end ArnoldHyper
