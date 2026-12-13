import HyperbolicIndex
import HyperbolicExistence
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {F G : ℝ → ℝ}

theorem lattice_const {f : ℝ → ℝ} (hf : Continuous f)
    (ht : ∀ x, ∃ n : ℤ, f x = n*(2*π)) (x y : ℝ) : f x ≤ f y := by
  obtain ⟨m,hm⟩ := ht x
  obtain ⟨n,hn⟩ := ht y
  by_contra! h
  have ha : n < m := by
    rw [hm, hn] at h
    exact_mod_cast (lt_of_mul_lt_mul_right h (by positivity : 0 ≤ 2*π))
  have hb : (n:ℝ) + 1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
  have hp := Real.pi_pos
  have hcomp := isPreconnected_univ.intermediate_value
    (mem_univ y) (mem_univ x) hf.continuousOn
  obtain ⟨u,_,hu⟩ := hcomp (a:=(n:ℝ)*(2*π)+π)
    (by constructor <;> nlinarith)
  obtain ⟨l,hl⟩ := ht u
  have he : (2*(l:ℝ) - 2*n - 1)*π = 0 := by linarith
  have hc := (mul_eq_zero.mp he).resolve_right hp.ne'
  have : 2*l - 2*n - 1 = 0 := by exact_mod_cast hc
  omega

theorem Phase.unique {D p : ℝ} {F A B L N : ℝ → ℝ}
    (h : Phase D F p A L) (k : Phase D F p B N) :
    (∃ i : ℤ, ∀ x, A x = B x + i*(2*Real.pi)) ∧ L = N := by
  have hh (T U : ℝ → ℝ) (hp : Phase D F p T U) (x : ℝ) :
      Complex.exp (Complex.mk (U x) (T x)) = Z D F x := by
    apply Complex.ext
    · simpa only [Complex.exp_re, Z, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        using (hp.cos x).symm
    · simpa only [Complex.exp_im, Z, Complex.add_im, Complex.ofReal_re, Complex.mul_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
        using (hp.sin x).symm
  have he (x : ℝ) := Complex.exp_eq_exp_iff_exists_int.mp
    ((hh A L h x).trans (hh B N k x).symm)
  have hl (x : ℝ) : ∃ n : ℤ, A x - B x = n*(2*π) := by
    obtain ⟨n,hn⟩ := he x
    refine ⟨n,?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hle := lattice_const (h.smA.continuous.sub k.smA.continuous) hl
  obtain ⟨n,hn⟩ := hl 0
  refine ⟨⟨n, fun x => ?_⟩, funext fun x => ?_⟩
  · linarith [hle x 0, hle 0 x]
  · obtain ⟨j,hj⟩ := he x
    simpa using congrArg Complex.re hj

theorem all_windings (D : ℝ) (hD : 1 < D) (m : ℤ) (hm : 2 ≤ m) :
    ∃ f : Space D, turn D f.fn = m*(2*π) := by
  obtain ⟨u,l,h⟩ := existence_data D hD m hm
  have hh := h.rebuild_hyper hD ⟨m,rfl⟩
  exact ⟨⟨_,hh⟩, (h.phase hD).turn_eq hh⟩

#print axioms Phase.unique
#print axioms all_windings
end ArnoldHyper



