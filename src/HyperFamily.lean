import HyperbolicSpace
import HyperbolicExistence

/-! Continuity in the compact-open smooth topology for parameter-dependent maps,
including antiderivatives, composition and inverses. -/
noncomputable section
namespace ArnoldHyper
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {D : ℝ} {f g : X → ℝ → ℝ}

def df (f : X → ℝ → ℝ) (x : X) := deriv (f x)

def CJ : ℕ → (X → ℝ → ℝ) → Prop
  | 0, f => Continuous (uncurry f)
  | n+1, f => CJ n f ∧ CJ n (df f)

abbrev SF (f : X → ℝ → ℝ) := ∀ x, ContDiff ℝ ∞ (f x)

omit [TopologicalSpace X] in
theorem SF.df' (h : SF f) : SF (df f) :=
  fun x => (contDiff_infty_iff_deriv.mp (h x)).2

structure Family (f : X → ℝ → ℝ) : Prop where
  sm : SF f
  jc : ∀ n, CJ n f

theorem Family.der (h : Family f) : Family (df f) :=
  ⟨SF.df' h.sm,fun n => (show CJ n f ∧ CJ n (df f) from h.jc (n+1)).2⟩

theorem Family.cont (h : Family f) : Continuous (uncurry f) := h.jc 0

theorem family_of_df (s : SF f) (h : Continuous (uncurry f)) (d : Family (df f)) : Family f := by
  refine ⟨s,?_⟩
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨ih,d.jc n⟩

theorem family_of_jets (s : SF f)
    (h : ∀ n : ℕ, Continuous (fun p : X × ℝ => deriv^[n] (f p.1) p.2)) : Family f := by
  refine ⟨s,?_⟩
  intro n
  induction n generalizing f with
  | zero => exact h 0
  | succ n ih =>
    refine ⟨ih s h,ih (SF.df' s) ?_⟩
    intro k
    simpa only [iterate_succ_apply, df] using h (k+1)

theorem Family.cont_jet' (h : Family f) (n : ℕ) :
    Continuous (fun p : X × ℝ => deriv^[n] (f p.1) p.2) := by
  induction n generalizing f with
  | zero => exact h.cont
  | succ n ih => simpa only [df,iterate_succ_apply] using ih h.der

theorem family_space {w : X → Space D} (h : Continuous w) :
    Family (fun x => (w x).fn) :=
  family_of_jets (fun x => (w x).hyp.sm) fun n =>
    (cont_jet n).comp ((h.comp continuous_fst).prodMk continuous_snd)

theorem family_to_space {w : X → Space D} (h : Family (fun x => (w x).fn)) :
    Continuous w := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact h.cont_jet' n

theorem family_fixed {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    Family (fun _ : X => v) :=
  family_of_jets (fun _ => hv) (fun n => (hv.iterate_deriv n).continuous.comp continuous_snd)

theorem family_const {v : X → ℝ} (hv : Continuous v) :
    Family (fun x : X => fun _ : ℝ => v x) := by
  refine family_of_df (fun _ => contDiff_const) (hv.comp continuous_fst) ?_
  have h : df (fun x : X => fun _ : ℝ => v x) = fun _ => fun _ => 0 := by
    funext x y
    exact (hasDerivAt_const _ _).deriv
  rw [h]
  exact family_fixed contDiff_const

theorem cj_add {n : ℕ} (hf : CJ n f) (hg : CJ n g) (sf : SF f) (sg : SF g) :
    CJ n (fun x y => f x y + g x y) := by
  induction n generalizing f g with
  | zero => exact (show Continuous (uncurry f) from hf).add hg
  | succ n ih =>
    rw [CJ] at hf hg ⊢
    refine ⟨ih hf.1 hg.1 sf sg,?_⟩
    have dd : df (fun x y => f x y + g x y) = fun x y => df f x y + df g x y := by
      funext x y
      exact ((diff (sf x) y).fun_add (diff (sg x) y)).deriv
    rw [dd]
    exact ih hf.2 hg.2 (SF.df' sf) (SF.df' sg)

theorem Family.add (h : Family f) (k : Family g) :
    Family (fun x y => f x y + g x y) :=
  ⟨fun x => (h.sm x).add (k.sm x),fun n => cj_add (h.jc n) (k.jc n) h.sm k.sm⟩

theorem cj_mul {n : ℕ} (hf : CJ n f) (hg : CJ n g) (sf : SF f) (sg : SF g) :
    CJ n (fun x y => f x y * g x y) := by
  induction n generalizing f g with
  | zero => exact (show Continuous (uncurry f) from hf).mul hg
  | succ n ih =>
    rw [CJ] at hf hg ⊢
    refine ⟨ih hf.1 hg.1 sf sg,?_⟩
    have dd : df (fun x y => f x y * g x y) =
        fun x y => df f x y * g x y + f x y * df g x y := by
      funext x y
      exact ((diff (sf x) y).fun_mul (diff (sg x) y)).deriv
    rw [dd]
    exact cj_add (ih hf.2 hg.1 (SF.df' sf) sg) (ih hf.1 hg.2 sf (SF.df' sg))
      (fun x => (SF.df' sf x).mul (sg x)) (fun x => (sf x).mul (SF.df' sg x))

theorem Family.mul (h : Family f) (k : Family g) :
    Family (fun x y => f x y * g x y) :=
  ⟨fun x => (h.sm x).mul (k.sm x),fun n => cj_mul (h.jc n) (k.jc n) h.sm k.sm⟩

theorem Family.sub (h : Family f) (k : Family g) :
    Family (fun x y => f x y - g x y) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    h.add ((family_const (continuous_const (y := (-1:ℝ)))).mul k)

theorem Family.inv (h : Family f) (hx : ∀ x y, f x y ≠ 0) :
    Family (fun x y => (f x y)⁻¹) := by
  let v := fun x y => (f x y)⁻¹
  have sv : SF v := fun x => (h.sm x).inv (hx x)
  have he : df v = fun x y => (-1:ℝ) * df f x y * v x y * v x y := by
    funext x y
    exact ((diff (h.sm x) y).fun_inv (hx x y)).deriv.trans (by
      unfold df v
      rw [div_eq_mul_inv, ← inv_pow]
      ring)
  refine ⟨sv,?_⟩
  change ∀ n, CJ n v
  intro n
  induction n with
  | zero => exact h.cont.inv₀ (fun p => hx p.1 p.2)
  | succ n ih =>
    rw [CJ, he]
    have hm := (family_const (continuous_const (y := (-1:ℝ)))).mul h.der
    exact ⟨ih, cj_mul (cj_mul (hm.jc n) ih hm.sm sv) ih
      (fun x => (hm.sm x).mul (sv x)) sv⟩

theorem Family.log (h : Family f) (hx : ∀ x y, f x y ≠ 0) :
    Family (fun x y => Real.log (f x y)) := by
  refine family_of_df (fun x => (h.sm x).log (hx x))
    (h.cont.log (fun p => hx p.1 p.2)) ?_
  have he : df (fun x y => Real.log (f x y)) = fun x y => df f x y * (f x y)⁻¹ := by
    funext x y
    exact ((diff (h.sm x) y).log (hx x y)).deriv.trans (div_eq_mul_inv _ _)
  rw [he]
  exact h.der.mul (h.inv hx)

theorem Family.exp (h : Family f) : Family (fun x y => Real.exp (f x y)) := by
  let v := fun x y => Real.exp (f x y)
  have sv : SF v := fun x => (h.sm x).exp
  have he : df v = fun x y => v x y * df f x y := by
    funext x y
    exact (diff (h.sm x) y).exp.deriv
  refine ⟨sv,?_⟩
  change ∀ n, CJ n v
  intro n
  induction n with
  | zero => exact h.cont.rexp
  | succ n ih =>
    rw [CJ, he]
    exact ⟨ih,cj_mul ih (h.der.jc n) sv h.der.sm⟩

theorem Family.integral (h : Family f) :
    Family (fun x y => ∫ s in (0:ℝ)..y, f x s) := by
  let v := fun (x : X) (y : ℝ) => ∫ s in (0:ℝ)..y, f x s
  have hd (x : X) (y : ℝ) : HasDerivAt (v x) (f x y) y :=
    intervalIntegral.integral_hasDerivAt_right ((h.sm x).continuous.intervalIntegrable _ _)
      ((h.sm x).continuous.stronglyMeasurableAtFilter _ _) (h.sm x).continuous.continuousAt
  have he : df v = f := by funext x y; exact (hd x y).deriv
  have hs : SF v := by
    intro x
    refine contDiff_infty_iff_deriv.mpr ⟨fun y => (hd x y).differentiableAt,?_⟩
    change ContDiff ℝ ∞ (df v x)
    rw [he]
    exact h.sm x
  refine family_of_df hs ?_ (he.symm ▸ h)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : X × ℝ => f p.1) (a₀ := 0)
    (h.cont.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd


theorem cj_comp {n : ℕ} (hf : CJ n f) (hg : CJ n g) (sf : SF f) (sg : SF g) :
    CJ n (fun x y => f x (g x y)) := by
  induction n generalizing f g with
  | zero =>
    exact (show Continuous (uncurry f) from hf).comp
      (continuous_fst.prodMk (show Continuous (uncurry g) from hg))
  | succ n ih =>
    rw [CJ] at hf hg ⊢
    refine ⟨ih hf.1 hg.1 sf sg,?_⟩
    have dd : df (fun x y => f x (g x y)) =
        fun x y => df f x (g x y) * df g x y := by
      funext x y
      exact ((diff (sf x) (g x y)).comp y (diff (sg x) y)).deriv
    rw [dd]
    exact cj_mul (ih hf.2 hg.1 (SF.df' sf) sg) hg.2
      (fun x => (SF.df' sf x).comp (sg x)) (SF.df' sg)

theorem Family.comp (h : Family f) (k : Family g) :
    Family (fun x y => f x (g x y)) :=
  ⟨fun x => (h.sm x).comp (k.sm x),fun n => cj_comp (h.jc n) (k.jc n) h.sm k.sm⟩

theorem Family.inverse (h : Family f) (hpos : ∀ x y, 0 < df f x y)
    (hb : ∀ x, Bijective (f x)) : Family (fun x => invFun (f x)) := by
  let v := fun x => invFun (f x)
  have he (x : X) (y : ℝ) : f x (v x y) = y := invFun_eq ((hb x).2 y)
  have hc : Continuous (uncurry v) := by
    have hh (y : ℝ) : Continuous (fun p : X × ℝ => f p.1 y) :=
      h.cont.comp (continuous_fst.prodMk continuous_const)
    have hm (x : X) : StrictMono (f x) := strictMono_of_deriv_pos (hpos x)
    refine continuous_iff_continuousAt.mpr fun p => tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      have ha' : f p.1 a < p.2 := by
        have h1 := (hm p.1).lt_iff_lt.mpr ha
        change _ < f p.1 (v p.1 p.2) at h1
        rwa [he] at h1
      have hev := ((continuous_snd.sub (hh a)).continuousAt (x := p)).tendsto.eventually_const_lt
        (sub_pos.mpr ha')
      filter_upwards [hev] with q hq
      apply (hm q.1).lt_iff_lt.mp
      change _ < f q.1 (v q.1 q.2)
      rw [he]
      exact sub_pos.mp hq
    · intro b hb'
      have hb'' : p.2 < f p.1 b := by
        have h1 := (hm p.1).lt_iff_lt.mpr hb'
        change f p.1 (v p.1 p.2) < _ at h1
        rwa [he] at h1
      have hev := (((hh b).sub continuous_snd).continuousAt (x := p)).tendsto.eventually_const_lt
        (sub_pos.mpr hb'')
      filter_upwards [hev] with q hq
      apply (hm q.1).lt_iff_lt.mp
      change f q.1 (v q.1 q.2) < _
      rw [he]
      exact sub_pos.mp hq
  have hh (x : X) := inv_facts (h.sm x) (hpos x) (hb x)
  have sv : SF v := fun x => (hh x).1
  have hg := h.der.inv (fun x y => (hpos x y).ne')
  have hed : df v = fun x y => (df f x (v x y))⁻¹ := by
    funext x y
    exact ((hh x).2 y).deriv
  refine ⟨sv,?_⟩
  change ∀ n, CJ n v
  intro n
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [CJ,hed]
    exact ⟨ih,cj_comp (f := fun x y => (df f x y)⁻¹) (g := v) (hg.jc n) ih hg.sm sv⟩

end ArnoldHyper
