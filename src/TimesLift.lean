import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A logarithm on a real vector space, via the exponential covering. -/
noncomputable section
namespace Arnold1996.Sample
open Complex Topology Set
open scoped Real

abbrev NZ := { z : ℂ // z ≠ 0 }
def expon (z : ℂ) : NZ := ⟨cexp z, Complex.exp_ne_zero z⟩
def turn : ℂ := 2 * π * I

theorem turn_ne : turn ≠ 0 := by
  unfold turn
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem index_cont {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) {i : X → ℤ} (hi : ∀ x, f x = (i x : ℂ) * turn) :
    Continuous i := by
  apply Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.mpr
  have hc : Continuous fun x => (f x / turn).re :=
    continuous_re.comp (hf.div_const turn)
  apply hc.congr
  intro x
  rw [hi, mul_div_cancel_right₀ _ turn_ne]
  simp

/-- Each slit disk admits a continuous branch of the logarithm. -/
theorem exp_cover : IsCoveringMap expon := by
  have he : Continuous expon := continuous_exp.subtype_mk _
  intro x
  let U : Set NZ := { y | y.val / x.val ∈ slitPlane }
  have hx : x ∈ U := by
    change x.val / x.val ∈ slitPlane
    rw [div_self x.property]
    exact one_mem_slitPlane
  have hu : IsOpen U := isOpen_slitPlane.preimage (continuous_subtype_val.div_const x.val)
  let L : U → ℂ := fun y => log (y.val.val / x.val) + log x.val
  have hL : Continuous L :=
    (((continuous_subtype_val.comp continuous_subtype_val).div_const x.val).clog
      (fun y : U => y.property)).add continuous_const
  have hle (y : U) : cexp (L y) = y.val.val := by
    dsimp [L]
    rw [exp_add, exp_log (div_ne_zero y.val.property x.property), exp_log x.property,
      div_mul_cancel₀ _ x.property]
  let V := expon ⁻¹' U
  let g : V → U := fun z => ⟨expon z.val,z.property⟩
  have hg : Continuous g := (he.comp continuous_subtype_val).subtype_mk _
  have hx' (z : V) : ∃ n : ℤ, z.val = L (g z) + (n : ℂ)*turn :=
    exp_eq_exp_iff_exists_int.mp (hle (g z)).symm
  choose i hi using hx'
  have ci : Continuous i := index_cont (continuous_subtype_val.sub (hL.comp hg))
    (fun z => sub_eq_iff_eq_add'.mpr (hi z))
  let G (p : U × ℤ) := L p.1 + (p.2 : ℂ)*turn
  have hG (p : U × ℤ) : expon (G p) = p.1.val := by
    apply Subtype.ext
    change cexp (L p.1 + (p.2 : ℂ) * (2 * π * I)) = p.1.val.val
    rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, hle]
  have hm (p : U × ℤ) : G p ∈ V := by
    change expon (G p) ∈ U
    rw [hG]
    exact p.1.property
  let J (p : U × ℤ) : V := ⟨G p,hm p⟩
  have hgj (p : U × ℤ) : g (J p) = p.1 := Subtype.ext (hG p)
  have hcj : Continuous J := by
    have hc : Continuous fun n : ℤ => (n : ℂ) := continuous_of_discreteTopology
    exact ((hL.comp continuous_fst).add ((hc.comp continuous_snd).mul continuous_const)).subtype_mk _
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ℤ)
  refine ⟨inferInstance, U,hx,hu,hu.preimage he,?_⟩
  refine ⟨{ toFun := fun z => (g z,i z),
             invFun := J,
             left_inv := fun z => Subtype.ext (hi z).symm,
             right_inv := ?_,
             continuous_toFun := hg.prodMk ci,
             continuous_invFun := hcj }, fun _ => rfl⟩
  intro p
  apply Prod.ext (hgj p)
  change i (J p) = p.2
  have h := hi (J p)
  rw [hgj] at h
  change L p.1 + (p.2 : ℂ)*turn = L p.1 + (i (J p) : ℂ)*turn at h
  have h' := mul_right_cancel₀ turn_ne (add_left_cancel h)
  exact_mod_cast h'.symm

theorem log_lift (f : ℝ × ℂ → ℂ) (hf : Continuous f) (hn : ∀ p, f p ≠ 0) :
    ∃ L : ℝ × ℂ → ℂ, Continuous L ∧ ∀ p, cexp (L p) = f p := by
  let F : C(ℝ × ℂ, NZ) := ⟨fun p => ⟨f p, hn p⟩, hf.subtype_mk _⟩
  have hb : expon (log (f 0)) = F 0 := Subtype.ext (exp_log (hn _))
  obtain ⟨L,⟨_,hL⟩,_⟩ := exp_cover.existsUnique_continuousMap_lifts F 0 _ hb
  exact ⟨L,L.continuous,fun p => congrArg Subtype.val (congrFun hL p)⟩

theorem exp_const {f : ℝ × ℂ → ℂ} (hf : Continuous f) (hc : ∀ p, cexp (f p) = 1) :
    ∃ k : ℤ, ∀ p, f p = (k : ℂ)*turn := by
  choose i hi using fun p => exp_eq_one_iff.mp (hc p)
  have ci := index_cont hf hi
  refine ⟨i 0,fun p => ?_⟩
  have he : i p = i 0 := PreconnectedSpace.constant inferInstance ci
  exact (hi p).trans (by rw [he]; rfl)

end Arnold1996.Sample
