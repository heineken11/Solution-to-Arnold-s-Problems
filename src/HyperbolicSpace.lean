import Hyperbolic
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {F G : ℝ → ℝ}

/-- The subspace topology given by compact-uniform convergence of every derivative. -/
@[ext] structure Space (D : ℝ) where
  fn : ℝ → ℝ
  hyp : Hyper D fn

def jet (f : Space D) (n : ℕ) : C(ℝ,ℝ) :=
  ⟨deriv^[n] f.fn, (ContDiff.iterate_deriv n f.hyp.sm).continuous⟩

instance : TopologicalSpace (Space D) := TopologicalSpace.induced jet inferInstance

theorem cont_jet (n : ℕ) :
    Continuous (fun w : Space D × ℝ => deriv^[n] w.1.fn w.2) := by
  have hc : Continuous (jet (D:=D)) := continuous_induced_dom
  exact (((continuous_apply n).comp hc).comp continuous_fst).eval continuous_snd

theorem cont_z :
    Continuous (fun w : Space D × ℝ => Z D w.1.fn w.2) :=
  (Complex.continuous_ofReal.comp (cont_jet 1)).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul (cont_jet 0))).mul continuous_const)

theorem derivZ (h : Hyper D F) (x : ℝ) :
    deriv (Z D F) x = ↑(deriv (deriv F) x) + ↑(D * deriv F x)*Complex.I :=
  ((diff (contDiff_infty_iff_deriv.mp h.sm).2 x).ofReal_comp.fun_add
    (((diff h.sm x).const_mul D).ofReal_comp.mul_const Complex.I)).deriv

theorem cont_dz :
    Continuous (fun w : Space D × ℝ => deriv (Z D w.1.fn) w.2) := by
  simp_rw [fun (w : Space D × ℝ) => derivZ w.1.hyp w.2]
  exact (Complex.continuous_ofReal.comp (cont_jet 2)).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul (cont_jet 1))).mul continuous_const)

theorem cont_turn : Continuous (fun f : Space D => turn D f.fn) := by
  have hc : Continuous (uncurry fun (f : Space D) x => deriv (Z D f.fn) x / Z D f.fn x) :=
    cont_dz.div cont_z (fun w => w.1.hyp.nz _)
  have he := Complex.continuous_im.comp
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ:=MeasureTheory.volume) hc 0 (2*π))
  simpa only [turn, lift, intervalIntegral.integral_same, add_zero, Complex.add_im,
    add_sub_cancel_left, comp_def] using he

theorem turn_le {s : Set (Space D)} (hs : IsPreconnected s) {f g : Space D} (hf : f ∈ s)
    (hg : g ∈ s) : turn D f.fn ≤ turn D g.fn := by
  obtain ⟨m,hm⟩ := turn_integral f.hyp
  obtain ⟨n,hn⟩ := turn_integral g.hyp
  by_contra! h
  have ht := hs.intermediate_value hg hf cont_turn.continuousOn
  have ha : n < m := by
    rw [hm, hn] at h
    exact_mod_cast (lt_of_mul_lt_mul_right h (by positivity : 0 ≤ 2*π))
  have hb : (n:ℝ) + 1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
  have hp := Real.pi_pos
  obtain ⟨u,_,hu⟩ := ht (a:=(n:ℝ)*(2*π)+π) (by
    constructor
    · change turn D g.fn ≤ _
      rw [hn]; linarith
    · change _ ≤ turn D f.fn
      rw [hm]; nlinarith)
  obtain ⟨l,hl⟩ := turn_integral u.hyp
  change turn D u.fn = _ at hu
  have he : (2*(l:ℝ) - 2*n - 1)*π = 0 := by linarith
  have hc := (mul_eq_zero.mp he).resolve_right hp.ne'
  have : 2*l - 2*n - 1 = 0 := by exact_mod_cast hc
  omega

theorem smooth_iterates {f : ℝ → ℝ → ℝ}
    (h : ContDiff ℝ ∞ (fun w : ℝ × ℝ => f w.1 w.2)) (n : ℕ) :
    ContDiff ℝ ∞ (fun w : ℝ × ℝ => deriv^[n] (f w.1) w.2) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let g (w : ℝ × ℝ) := deriv^[n] (f w.1) w.2
    have hg : ContDiff ℝ ∞ g := ih
    have h' : ContDiff ℝ ∞ (fun w => fderiv ℝ g w (0,1)) :=
      (hg.fderiv_right le_rfl).clm_apply contDiff_const
    convert h' using 1
    ext w
    rw [iterate_succ_apply']
    exact (((hg.differentiable (by simp)) w).hasFDerivAt.comp_hasDerivAt w.2
      ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2))).deriv

theorem smooth_family_cont {γ : ℝ → Space D}
    (h : ContDiff ℝ ∞ (fun w : ℝ × ℝ => (γ w.1).fn w.2)) : Continuous γ := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (smooth_iterates (f:=fun t => (γ t).fn) h n).continuous

theorem mem_of_smooth {f g : Space D} (h : JoinedSmooth D f.fn g.fn) :
    g ∈ connectedComponent f := by
  obtain ⟨γ,hc,hf,hg,hh⟩ := h
  let c : ℝ → Space D := fun t => ⟨γ t, hh t⟩
  have ha : f ∈ range c := ⟨0, Space.ext hf⟩
  have hb : g ∈ range c := ⟨1, Space.ext hg⟩
  exact (isPreconnected_range (smooth_family_cont (γ:=c) hc)).subset_connectedComponent ha hb

theorem mem_iff_turn (hD : 1 < D) (f g : Space D) :
    g ∈ connectedComponent f ↔ turn D f.fn = turn D g.fn := by
  constructor
  · intro h
    exact le_antisymm (turn_le isPreconnected_connectedComponent mem_connectedComponent h)
      (turn_le isPreconnected_connectedComponent h mem_connectedComponent)
  · intro h
    exact mem_of_smooth (join_of_turn hD f.hyp g.hyp h)

#print axioms mem_iff_turn
end ArnoldHyper
