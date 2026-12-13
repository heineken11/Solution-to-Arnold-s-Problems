import TubeSmall
import TubeRealIdentity

/-! Local holomorphic extension of a cap volume in all raw coefficients. -/
noncomputable section
namespace Arnold1987.AllDims
open Filter Topology MvPolynomial
variable {ι : Type} [Fintype ι] {x : ι → ℝ}

private def Extends (x : ι → ℝ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ g : (ι → ℂ) → ℂ, AnalyticAt ℂ g (complexify x) ∧
    ∀ᶠ y in 𝓝 x, g (complexify y) = (f y : ℂ)

variable {f g : (ι → ℝ) → ℝ}

private lemma ex_const (c : ℝ) : Extends x (fun _ => c) :=
  ⟨_, analyticAt_const, Eventually.of_forall (fun _ => rfl)⟩

private lemma ex_coord (i : ι) : Extends x (fun y => y i) :=
  ⟨_, (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ => ℂ) i).analyticAt _,
    Eventually.of_forall (fun _ => rfl)⟩

private lemma Extends.add (hf : Extends x f) (hg : Extends x g) :
    Extends x (fun y => f y + g y) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  refine ⟨_,hF.fun_add hG,?_⟩
  filter_upwards [ef,eg] with y hy hy'
  rw [hy,hy',Complex.ofReal_add]

private lemma Extends.mul (hf : Extends x f) (hg : Extends x g) :
    Extends x (fun y => f y * g y) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  refine ⟨_,hF.fun_mul hG,?_⟩
  filter_upwards [ef,eg] with y hy hy'
  rw [hy,hy',Complex.ofReal_mul]

private lemma Extends.pow (hf : Extends x f) (n : ℕ) :
    Extends x (fun y => f y ^ n) := by
  obtain ⟨F,hF,ef⟩ := hf
  refine ⟨_,hF.fun_pow n,?_⟩
  filter_upwards [ef] with y hy
  rw [hy,Complex.ofReal_pow]

private lemma Extends.div (hf : Extends x f) (hg : Extends x g) (hx : g x ≠ 0) :
    Extends x (fun y => f y / g y) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  have hn : G (complexify x) ≠ 0 := by rw [eg.self_of_nhds]; exact Complex.ofReal_ne_zero.mpr hx
  refine ⟨_,hF.fun_div hG hn,?_⟩
  filter_upwards [ef,eg] with y hy hy'
  rw [hy,hy',Complex.ofReal_div]

private lemma Extends.sqrt (hf : Extends x f) (hx : ∀ᶠ y in 𝓝 x, 0 < f y) :
    Extends x (fun y => Real.sqrt (f y)) := by
  obtain ⟨F,hF,ef⟩ := hf
  have hs : F (complexify x) ∈ Complex.slitPlane := by
    rw [ef.self_of_nhds,Complex.ofReal_mem_slitPlane]; exact hx.self_of_nhds
  refine ⟨_,((hF.clog hs).fun_mul (analyticAt_const (v:=((1/2:ℝ):ℂ)))).cexp,?_⟩
  filter_upwards [ef,hx] with y hy hy'
  rw [Function.comp_apply,hy,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy',Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_log hy'.le]

private lemma ex_eval {j : Type} (P : MvPolynomial j ℝ)
    (F : (ι → ℝ) → j → ℝ) (hf : ∀ i, Extends x (fun y => F y i)) :
    Extends x (fun y => eval (F y) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact ex_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (hf i)

private lemma raw_square (h d : ℕ) (x : Param h d → ℝ) :
    Extends x (fun y => (axialP y)^2 + ‖firstQ y‖^2) ∧
    Extends x (fun y => (axialP y)^2 + ‖firstQ y‖^2 + ‖secondB y‖^2) := by
  have H (Q : RawHD h d) : Extends x (fun y => eval (attachZ y 0) Q) := by
    apply ex_eval
    rintro (i|i|i)
    · fin_cases i
      · exact ex_coord (x:=x) (.inl 0)
      · exact ex_coord (x:=x) (.inl 1)
      · exact ex_const 0
    · exact ex_coord (x:=x) (.inr (.inl i))
    · exact ex_coord (x:=x) (.inr (.inr i))
  simpa only [attachZ_vec, eval_P, eval_N] using And.intro (H P₀) (H N₀)

theorem complex_extension {h d : ℕ} (hd : 0 < d) {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (x : Param h d → ℝ) (hx : x ∈ smallCap e) :
    ∃ f : (Param h d → ℂ) → ℂ, AnalyticAt ℂ f (complexify x) ∧
      ∀ᶠ y in 𝓝 x, f (complexify y) = (volumeFn e y : ℂ) := by
  obtain ⟨P⟩ := existence h hd he
  let N := fun y : Param h d → ℝ => normAll (axialP y) (firstQ y) (secondB y)
  let A := fun y : Param h d → ℝ => aAll (axialP y) (firstQ y) (secondB y)
  let T := fun y : Param h d → ℝ => offsetC y / N y
  have hu := (small_real h hd he he1).2.1.eventually_mem hx
  obtain ⟨hp,hn⟩ := raw_square h d x
  have hN : Extends x N := hn.sqrt (hu.mono fun _ hy => Real.sqrt_pos.mp hy.1)
  have hA : Extends x A :=
    (hp.sqrt (hu.mono fun _ hy => Real.sqrt_pos.mp
      ((div_pos_iff_of_pos_right hy.1).mp hy.2.1))).div hN hx.1.ne'
  have hT : Extends x T := (ex_coord (x:=x) (.inl 1)).div hN hx.1.ne'
  have hM : Extends x (fun y => P.M (A y) (T y)) := by
    obtain ⟨p,hp⟩ := P.mp
    simp only [hp]
    apply ex_eval
    intro i
    fin_cases i
    · exact hA
    · exact hT
    · exact ex_const _
  obtain ⟨f,hf,ef⟩ := hM.div (hA.pow (2*h+1)) (pow_ne_zero _ hx.2.1.ne')
  refine ⟨f,hf,?_⟩
  filter_upwards [hu,ef] with y hy ey
  rw [ey]
  apply congrArg Complex.ofReal
  have H : A y ^ (2*h+1) * volumeFn e y = P.M (A y) (T y) := by
    have H' := P.cut he he1 (axialP y) (firstQ y) (secondB y) (offsetC y) hy.1 hy.2.1
    rw [value,part,part,if_neg hy.2.2.1.not_ge,if_neg hy.2.2.2.1.not_ge,
      if_pos (show T y + -A y ≤ -e from hy.2.2.2.2.le), sub_zero] at H'
    exact H'
  rw [← H,mul_div_cancel_left₀ _ (pow_ne_zero _ (show A y ≠ 0 from hy.2.1.ne'))]

#print axioms complex_extension

end Arnold1987.AllDims
