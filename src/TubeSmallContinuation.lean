import TubeSmall
import TubeRealIdentity

/-! # A single quartic equation for the small cap and all its continuations

The chart containing the initial volume germ can be compared on its real
slice only. Across later chart changes the two holomorphic branches agree
on a neighborhood of a transition point. No global single-valued branch is
assumed, so the same proof applies to chains returning to an earlier chart.
-/
noncomputable section
namespace Arnold1987.AllDims
open MvPolynomial Set Filter Topology
variable {h d : ℕ} {e : ℝ}

abbrev ComplexParams (h d : ℕ) := Param h d → ℂ
abbrev ComplexPoly (h d : ℕ) := MvPolynomial (Idx h d) ℂ

/-- Finite analytic continuation from the actual real volume on the open
small-cap chamber. Each chart is open and connected. -/
inductive CapContinuation (e : ℝ) :
    Set (ComplexParams h d) → (ComplexParams h d → ℂ) → Prop where
  | start {U f} (ho : IsOpen U) (hu : IsPreconnected U) (hf : AnalyticOnNhd ℂ f U)
      (x : Param h d → ℝ) (hx : x ∈ smallCap e) (hxu : complexify x ∈ U)
      (he : ∀ᶠ y in 𝓝 x, f (complexify y) = (volumeFn e y : ℂ)) : CapContinuation e U f
  | step {U V f g} (hprior : CapContinuation e U f) (ho : IsOpen V) (hv : IsPreconnected V)
      (hg : AnalyticOnNhd ℂ g V) (z : ComplexParams h d)
      (hz : z ∈ U ∩ V) (he : f =ᶠ[𝓝 z] g) : CapContinuation e V g

theorem CapContinuation.open_domain {U : Set (ComplexParams h d)} {f}
    (c : CapContinuation e U f) : IsOpen U := by
  cases c with
  | start ho _ _ _ _ _ _ => exact ho
  | step _ ho _ _ _ _ _ => exact ho

theorem eval_analytic {U : Set (ComplexParams h d)} {f}
    (hf : AnalyticOnNhd ℂ f U) (P : ComplexPoly h d) :
    AnalyticOnNhd ℂ (fun y => eval (attachZ y (f y)) P) U := by
  intro x hx
  have ha (j : Param h d) : AnalyticAt ℂ (fun y : ComplexParams h d => y j) x :=
    (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ => ℂ) j).analyticAt x
  have hh (i : Idx h d) : AnalyticAt ℂ (fun y => attachZ y (f y) i) x := by
    rcases i with i|i
    · fin_cases i
      · exact ha (.inl 0)
      · exact ha (.inl 1)
      · exact hf x hx
    · exact ha (.inr i)
  induction P using MvPolynomial.induction_on with
  | C k => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.fun_mul (hh i)

theorem eval_lift_complex (x : Param h d → ℝ) (z : ℝ) (Q : RawHD h d) :
    eval (attachZ (complexify x) (z:ℂ)) (MvPolynomial.map Complex.ofRealHom Q) =
      (eval (attachZ x z) Q : ℂ) := by
  have he : attachZ (complexify x) (z:ℂ) = Complex.ofRealHom ∘ attachZ x z := by
    funext j
    rcases j with j|j
    · fin_cases j <;> rfl
    · rfl
  rw [he,eval_map,← eval₂_comp]
  rfl

theorem CapContinuation.propagate {P : ComplexPoly h d}
    (hopen : IsOpen (smallCap (h:=h) (d:=d) e))
    (hP : ∀ x ∈ smallCap e, eval (attachZ (complexify x) (volumeFn e x : ℂ)) P = 0)
    {U : Set (ComplexParams h d)} {f} (c : CapContinuation e U f) :
    ∀ z ∈ U, eval (attachZ z (f z)) P = 0 := by
  induction c with
  | @start U f ho hu hf x hx hxu he =>
    have hk : ∀ᶠ y in 𝓝 x, eval (attachZ (complexify y) (f (complexify y))) P = 0 := by
      filter_upwards [hopen.eventually_mem hx,he] with y hy hey
      rw [hey]; exact hP y hy
    exact fun _ hz => complex_zero_of_real_patch ho hu (eval_analytic hf P) x hxu hk hz
  | @step U V f g c ho hv hg z hz he ih =>
    have hk : (fun y => eval (attachZ y (g y)) P) =ᶠ[𝓝 z] 0 := by
      filter_upwards [c.open_domain.eventually_mem hz.1,he] with y hy hey
      rw [← hey]; exact ih y hy
    exact fun _ hy => (eval_analytic hg P).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hv hz.2 hk hy

theorem small_cap_quartic (h : ℕ) {d : ℕ} (hd : 0 < d)
    {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ∃ Q : RawHD h d, Q ≠ 0 ∧ degreeOf (.inl 2) Q ≤ 4 ∧
      (∀ x ∈ smallCap e, eval (attachZ x (volumeFn e x)) Q = 0) ∧
      let P := MvPolynomial.map Complex.ofRealHom Q
      P ≠ 0 ∧ degreeOf (.inl 2) P ≤ 4 ∧
        ∀ U f, CapContinuation e U f → ∀ z ∈ U, eval (attachZ z (f z)) P = 0 := by
  obtain ⟨_,hop,_,Q,hQ,hdeg,hreal⟩ := small_real h hd he he1
  refine ⟨Q,hQ,hdeg,hreal,?_,?_,?_⟩
  · intro hn
    apply hQ
    apply MvPolynomial.map_injective (f:=Complex.ofRealHom) Complex.ofReal_injective
    rwa [map_zero]
  · unfold degreeOf
    rw [degrees_map_of_injective Q (f:=Complex.ofRealHom) Complex.ofReal_injective]
    exact hdeg
  · intro U f hc
    apply CapContinuation.propagate hop _ hc
    intro x hx
    rw [eval_lift_complex,hreal x hx,Complex.ofReal_zero]

#print axioms small_cap_quartic
end Arnold1987.AllDims
