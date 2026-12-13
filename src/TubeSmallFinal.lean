import TubeSmallGerm
import TubeSmallContinuation

/-! # The small-cap germ and its algebraic continuations -/
noncomputable section
namespace Arnold1987.AllDims
open MvPolynomial Set Filter Topology Metric

/-- On a nonempty open chamber the actual cut-volume function is real analytic.
At every point it admits a complex analytic germ. One nonzero real quartic
relation works for this chamber, and its nonzero complexification annihilates
all continuations from it. The degree bound is in the volume variable alone. -/
theorem small_cap_continuations (h : ℕ) {d : ℕ} (hd : 0 < d)
    {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    (smallCap (h:=h) (d:=d) e).Nonempty ∧ IsOpen (smallCap (h:=h) (d:=d) e) ∧
    AnalyticOnNhd ℝ (volumeFn e) (smallCap (h:=h) (d:=d) e) ∧
    (∀ x ∈ smallCap (h:=h) (d:=d) e, ∃ U f, CapContinuation e U f ∧
      complexify x ∈ U ∧ AnalyticOnNhd ℂ f U ∧
      ∀ᶠ y in 𝓝 x, f (complexify y) = (volumeFn e y : ℂ)) ∧
    ∃ Q : RawHD h d, Q ≠ 0 ∧ degreeOf (.inl 2) Q ≤ 4 ∧
      (∀ x ∈ smallCap e, eval (attachZ x (volumeFn e x)) Q = 0) ∧
      let P := MvPolynomial.map Complex.ofRealHom Q
      P ≠ 0 ∧ degreeOf (.inl 2) P ≤ 4 ∧
        ∀ U f, CapContinuation e U f → ∀ z ∈ U, eval (attachZ z (f z)) P = 0 := by
  obtain ⟨hn,ho,ha,_⟩ := small_real h hd he he1
  refine ⟨hn,ho,ha,?_,small_cap_quartic h hd he he1⟩
  intro x hx
  obtain ⟨f,hf,hmatch⟩ := complex_extension hd he he1 x hx
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hh : AnalyticOnNhd ℂ f (ball (complexify x) r) := fun _ hz => hU hz
  have h0 := mem_ball_self (x:=complexify x) hr
  exact ⟨_,f,.start isOpen_ball (convex_ball _ _).isPreconnected hh x hx h0 hmatch,
    h0,hh,hmatch⟩

#print axioms small_cap_continuations
end Arnold1987.AllDims
