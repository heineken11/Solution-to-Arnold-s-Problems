import HyperbolicSpace
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {F G : ℝ → ℝ}

/-- Angle measured in the fixed frame. Zero of this expression defines a null line. -/
def nullQ (D : ℝ) (F : ℝ → ℝ) (x θ : ℝ) :=
  D*(D-1)*F x * Real.cos (θ-x)^2 + 2*((D-1)*deriv F x)*Real.cos (θ-x)*Real.sin (θ-x)
    + (deriv (deriv F) x + D*F x)*Real.sin (θ-x)^2

/-- A continuous real angle lift of one null line, with displacement in full turns. -/
def IsIndex (D : ℝ) (F : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ x, nullQ D F x (θ x) = 0) ∧
    ∀ x, θ (x + 2*π) = θ x + r*(2*π)

def crossIndex (D : ℝ) (F : ℝ → ℝ) := 1 - turn D F / (4*π)

theorem Phase.turn_eq {p : ℝ} {A L : ℝ → ℝ} (h : Phase D F p A L) (hf : Hyper D F) :
    turn D F = p := by
  obtain ⟨B,M,k⟩ := hf.phase
  have hh (T U : ℝ → ℝ) (q : ℝ) (hp : Phase D F q T U) (x : ℝ) :
      (deriv F x)^2 + (D*F x)^2 = Real.exp (U x)^2 := by
    rw [hp.cos, hp.sin]
    linear_combination Real.exp (U x)^2 * Real.sin_sq_add_cos_sq (T x)
  have he (x : ℝ) : deriv B x = deriv A x := by
    have hc := (h.det_formula hf.sm x).symm.trans (k.det_formula hf.sm x)
    rw [← hh A L p h x, hh B M _ k x] at hc
    have nz : (D-1)*Real.exp (M x)^2 ≠ 0 := by
      intro hz
      have hv := hf.neg x
      rw [k.det_formula hf.sm x, hz, zero_mul] at hv
      exact lt_irrefl _ hv
    exact (sub_right_inj.mp (mul_left_cancel₀ nz hc)).symm
  have hc (x : ℝ) : HasDerivAt (fun y => B y - A y) 0 x := by
    simpa only [he x,sub_self] using (diff k.smA x).fun_sub (diff h.smA x)
  have hd := is_const_of_deriv_eq_zero (fun s => (hc s).differentiableAt)
    (fun s => (hc s).deriv) (0+2*π) 0
  rw [h.step, k.step] at hd
  linarith

/- The difference in arguments between the first row and the doubled-angle
traceless coordinate has a global continuous branch in the open right half-plane. -/
def correction (a b c : ℝ) : ℂ :=
  Complex.ofReal (a*(a-c)+2*b^2) + Complex.ofReal (b*(a+c))*Complex.I

theorem correction_pos {a b c : ℝ} (h : a*c - b^2 < 0) :
    correction a b c ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [correction, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero]
  nlinarith [sq_nonneg a, sq_nonneg b]

theorem angle_bound {a b c r A : ℝ} (h : a*c-b^2 < 0)
    (ha : a = r*Real.sin A) (hb : b = r*Real.cos A) :
    |-(r*(a+c))/‖correction a b c‖| < 1 := by
  have hn := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (correction_pos h))
  rw [abs_div, abs_of_pos hn, div_lt_one hn]
  have hr : r^2 = a^2+b^2 := by
    rw [ha,hb]
    linear_combination -(r^2) * Real.sin_sq_add_cos_sq A
  have hpos : 0 < r^2 := by
    by_contra! hle
    have hz : r = 0 := by nlinarith [sq_nonneg r]
    rw [ha,hb,hz] at h; norm_num at h
  have heq : ‖correction a b c‖ ^2 = r^2*((a-c)^2+4*b^2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr]
    simp only [correction, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]; ring
  have hs : |-(r*(a+c))|^2 < ‖correction a b c‖^2 := by
    rw [heq,sq_abs]
    nlinarith [mul_neg_of_pos_of_neg hpos h]
  nlinarith [abs_nonneg (-(r*(a+c)))]

theorem cos_identity {a b c r A : ℝ} (h : a*c-b^2 < 0)
    (ha : a = r*Real.sin A) (hb : b = r*Real.cos A) (s : ℝ) :
    Real.cos (2*s - (π/2 - A) - (correction a b c).arg) =
    (r*(2*(a*Real.cos s^2+2*b*Real.cos s*Real.sin s+c*Real.sin s^2)-(a+c))) /
    ‖correction a b c‖ := by
  rw [Real.cos_sub, Complex.cos_arg (Complex.slitPlane_ne_zero (correction_pos h)),
    Complex.sin_arg, Real.cos_sub, Real.sin_sub (2*s) (π/2 - A), Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub, Real.cos_two_mul, Real.sin_two_mul]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  have hh : a^2+b^2 = r^2 := by
    rw [ha,hb]
    linear_combination r^2 * Real.sin_sq_add_cos_sq A
  have hn : r ≠ 0 := by
    intro hz; rw [ha,hb,hz] at h; norm_num at h
  apply mul_left_cancel₀ hn
  simp only [correction, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
  rw [show Real.sin A = a / r by rw [ha]; field_simp,
      show Real.cos A = b / r by rw [hb]; field_simp]
  field_simp
  rw [show Real.sin s ^2 = 1 - Real.cos s ^2 by linarith [Real.sin_sq_add_cos_sq s], ← hh]
  ring



structure AngleData (D : ℝ) (F : ℝ → ℝ) (γ w : ℝ → ℝ) : Prop where
  cont : Continuous γ
  offset : Continuous w
  step : ∀ x, γ (x+2*π) = γ x + (4*π - turn D F)
  per : Periodic w (2*π)
  bound : ∀ x, |w x| < 1
  null : ∀ x θ, nullQ D F x θ = 0 ↔ cos (2*θ - γ x) = w x

theorem angle_data (h : Hyper D F) : ∃ γ w, AngleData D F γ w := by
  obtain ⟨A,L,hp⟩ := h.phase
  let a := fun x => D*(D-1)*F x
  let b := fun x => (D-1)*deriv F x
  let c := fun x => deriv (deriv F) x + D*F x
  let r := fun x => (D-1)*Real.exp (L x)
  let q := fun x => correction (a x) (b x) (c x)
  have hn (x : ℝ) : a x*c x - b x^2 < 0 := h.neg x
  have ha (x : ℝ) : a x = r x * sin (A x) := by
    unfold a r
    linear_combination (D-1) * hp.sin x
  have hb (x : ℝ) : b x = r x * cos (A x) := by
    unfold b r
    rw [hp.cos]; ring
  have hq (x : ℝ) : q x ∈ Complex.slitPlane := correction_pos (hn x)
  have hqn (x : ℝ) := Complex.slitPlane_ne_zero (hq x)
  have f0 := h.sm.continuous
  have f1 := (contDiff_infty_iff_deriv.mp h.sm).2.continuous
  have f2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp h.sm).2).2.continuous
  have ca : Continuous a := continuous_const.mul f0
  have cb : Continuous b := continuous_const.mul f1
  have cc : Continuous c := f2.add (continuous_const.mul f0)
  have cr : Continuous r := continuous_const.mul hp.smL.continuous.rexp
  have cq : Continuous q :=
    (Complex.continuous_ofReal.comp ((ca.mul (ca.sub cc)).add
      (continuous_const.mul (cb.pow 2)))).add
    ((Complex.continuous_ofReal.comp (cb.mul (ca.add cc))).mul continuous_const)
  have carp : Continuous (fun x => (q x).arg) :=
    continuous_iff_continuousAt.mpr fun x =>
      (Complex.continuousAt_arg (hq x)).comp cq.continuousAt
  have pq : Periodic q (2*π) := fun x => by
    simp only [q,a,b,c,h.per x,per_deriv h.per x,per_deriv (per_deriv h.per) x]
  refine ⟨fun x => 2*x + (π/2 - A x) + (q x).arg, fun x => -(r x*(a x + c x))/‖q x‖,
    ⟨((continuous_const.mul continuous_id).add (continuous_const.sub hp.smA.continuous)).add carp,
      ((cr.mul (ca.add cc)).neg.div cq.norm fun x => norm_ne_zero_iff.mpr (hqn x)),?_,?_,?_,?_⟩⟩
  · intro x
    rw [hp.step,pq x]
    ring
  · intro x
    simp only [pq x,r,a,c,hp.per x,h.per x, per_deriv (per_deriv h.per) x]
  · exact fun x => angle_bound (hn x) (ha x) (hb x)
  · intro x θ
    have hr : r x ≠ 0 := by
      intro he
      have hh := hn x
      rw [ha,hb,he] at hh
      norm_num at hh
    change a x * cos (θ-x)^2 + 2*b x*cos (θ-x)*sin (θ-x) + c x*sin (θ-x)^2 = 0 ↔ _
    rw [show 2*θ-(2*x+(π/2-A x)+(q x).arg)=2*(θ-x)-(π/2-A x)-(q x).arg by ring]
    unfold q
    rw [cos_identity (hn x) (ha x) (hb x), div_left_inj' (norm_ne_zero_iff.mpr (hqn x))]
    constructor
    · intro he; rw [he]; ring
    · intro he
      apply mul_left_cancel₀ hr
      linarith



theorem eq_zero_of_step {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (hs : ∀ x, f (x+a) = f x + b) (hn : ∀ x, f x ≠ 0) : b = 0 := by
  have contra (c : ℝ) (hc : 0 < c) (d : ℝ) (he : ∀ x, f (x+d) = f x+c) : False := by
    have hi (n : ℕ) (x : ℝ) : f (x + n*d) = f x + n*c := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, he, ih]
        ring
    obtain ⟨n,h⟩ := exists_nat_gt (|f 0| / c)
    have h1 := (div_lt_iff₀ hc).mp h
    have h2 := hi n 0
    rw [zero_add] at h2
    have h3 := hi n (-(n*d))
    rw [neg_add_cancel] at h3
    have hv := isPreconnected_univ.intermediate_value
      (mem_univ (-(n*d))) (mem_univ (n*d)) hf.continuousOn
    obtain ⟨x,_,hx⟩ := hv (a:=0) (by
      constructor
      · linarith [le_abs_self (f 0)]
      · linarith [neg_le_abs (f 0)])
    exact hn x hx
  rcases lt_trichotomy b 0 with h|h|h
  · exact (contra (-b) (by linarith) (-a) (fun x => by
      have hh := hs (x + -a)
      rw [add_assoc,neg_add_cancel, add_zero] at hh
      linarith)).elim
  · exact h
  · exact (contra b h a hs).elim

theorem index_iff (hf : Hyper D F) (i : ℝ) : IsIndex D F i ↔ i = crossIndex D F := by
  obtain ⟨γ,w,h⟩ := angle_data hf
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hid : 2 * (crossIndex D F * (2*π)) = 4*π - turn D F := by
    unfold crossIndex
    field_simp
    ring
  constructor
  · rintro ⟨θ,hc,hn,hs⟩
    have he : 2*(i*(2*π)) - (4*π - turn D F) = 0 :=
      eq_zero_of_step (f:=fun x => 2*θ x - γ x) (a:=2*π)
        ((continuous_const.mul hc).sub h.cont)
        (fun x => by dsimp only; rw [hs, h.step];ring) (fun x hx => by
          dsimp only at hx
          have hv := (h.null x (θ x)).mp (hn x)
          rw [hx,Real.cos_zero] at hv
          have hb := h.bound x
          rw [← hv, abs_one] at hb
          exact lt_irrefl _ hb)
    apply mul_right_cancel₀ (by positivity : 2*π ≠ 0)
    linarith
  · rintro rfl
    refine ⟨fun x => (γ x + Real.arccos (w x))/2,
      (h.cont.add (Real.continuous_arccos.comp h.offset)).div_const _,?_,?_⟩
    · intro x
      apply (h.null x _).mpr
      rw [show 2*((γ x + Real.arccos (w x))/2) - γ x = Real.arccos (w x) by ring]
      exact Real.cos_arccos (abs_lt.mp (h.bound x)).1.le (abs_lt.mp (h.bound x)).2.le
    · intro x
      dsimp only
      rw [h.step, h.per x]
      linarith

theorem components_iff_index (hD : 1 < D) (f g : Space D) :
    g ∈ connectedComponent f ↔ ∃ i, IsIndex D f.fn i ∧ IsIndex D g.fn i := by
  rw [mem_iff_turn hD]
  simp only [index_iff f.hyp, index_iff g.hyp]
  constructor
  · intro h
    exact ⟨_,rfl, by rw [crossIndex,crossIndex,h]⟩
  · rintro ⟨i,rfl,hi⟩
    unfold crossIndex at hi
    exact (div_left_inj' (by positivity : 4*π ≠ 0)).mp (sub_right_inj.mp hi)

#print axioms index_iff
#print axioms components_iff_index


end ArnoldHyper
