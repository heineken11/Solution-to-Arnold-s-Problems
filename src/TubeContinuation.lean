import TubeUniversal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Arnold1987.AllDims
open MvPolynomial Set Filter
open scoped Topology
variable {h d m : ℕ}

/-- On one open patch the branch is an actual root of Q. Signs allow the
two normalization square roots to change independently. -/
def BranchPatch (r : ℕ) (Q : RawHD h d) (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ σ τ a₀ t₀ : ℝ, σ^2=1 ∧ τ^2=1 ∧ 0 < a₀ ∧ a₀ < 1 ∧
    ∀ᶠ w : ℝ × ℝ in 𝓝 (a₀,t₀), ∀ (p : ℝ) (q : Transverse (h+1))
      (b : Transverse d) (c z : ℝ), 0 < normAll p q b →
      aAll p q b = w.1 → c/normAll p q b = w.2 →
      (σ*w.1)^r * z = g (σ*w.1) (τ*w.2) → eval (vec p q b c z) Q = 0

private structure Dir (h d : ℕ) where
  p : ℝ
  q : Transverse (h+1)
  b : Transverse d
  hq : p^2 + ‖q‖^2 = 1
  hb : ‖b‖ = 1

private def inp (v : Dir h d) (θ n t z : ℝ) : InputHD h d :=
  vec (n*Real.cos θ*v.p) ((n*Real.cos θ) • v.q) ((n*Real.sin θ) • v.b) (n*t) z

private lemma inorm (v : Dir h d) {θ n : ℝ} (σ τ : ℝ)
    (hs : σ^2 = 1) (ht : τ^2 = 1) (ha : 0 < σ * Real.cos θ)
    (hn : 0 < τ * n) (t : ℝ) :
    let p := n*Real.cos θ*v.p
    let q := (n*Real.cos θ) • v.q
    let b := (n*Real.sin θ) • v.b
    0 < normAll p q b ∧ aAll p q b = σ * Real.cos θ ∧ n*t/normAll p q b = τ*t := by
  intro p q b
  have hp : p^2 + ‖q‖^2 = (n*Real.cos θ)^2 := by
    dsimp only [p,q]
    rw [norm_smul,Real.norm_eq_abs,mul_pow (|_|),sq_abs]
    linear_combination (n * Real.cos θ)^2 * v.hq
  have hq : normAll p q b = τ*n := by
    rw [normAll,hp, show ‖b‖ = |n*Real.sin θ| by simp [b,norm_smul,v.hb],sq_abs]
    have hn' : (n*Real.cos θ)^2 + (n*Real.sin θ)^2 = (τ*n)^2 := by
      rw [mul_pow τ, ht]
      linear_combination n^2 * Real.cos_sq_add_sin_sq θ
    rw [hn',Real.sqrt_sq hn.le]
  have K : (n * Real.cos θ)^2 = ((τ*n)*(σ*Real.cos θ))^2 := by
    simp only [mul_pow, ht, hs, one_mul]
  rw [aAll,hp,K,hq,Real.sqrt_sq (by positivity)]
  refine ⟨hn, mul_div_cancel_left₀ _ hn.ne', (div_eq_iff hn.ne').2 ?_⟩
  linear_combination -(n*t) * ht
private lemma analyticEval {F : ℝ → InputHD h d} {x : ℝ} (P : RawHD h d)
    (hf : ∀ i, AnalyticAt ℝ (fun y => F y i) x) :
    AnalyticAt ℝ (fun y => eval (F y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C k => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.fun_mul (hf i)

private lemma analyticInp {θ n t z : ℝ → ℝ} {x : ℝ} (v : Dir h d)
    (hθ : AnalyticAt ℝ θ x) (hn : AnalyticAt ℝ n x) (ht : AnalyticAt ℝ t x)
    (hz : AnalyticAt ℝ z x) :
    ∀ i, AnalyticAt ℝ (fun y => inp v (θ y) (n y) (t y) (z y) i) x := by
  intro i
  rcases i with i | (i|i)
  · fin_cases i
    · exact (hn.fun_mul (Real.analyticAt_cos.comp hθ)).fun_mul analyticAt_const
    · exact hn.fun_mul ht
    · exact hz
  · exact (hn.fun_mul (Real.analyticAt_cos.comp hθ)).fun_mul analyticAt_const
  · exact (hn.fun_mul (Real.analyticAt_sin.comp hθ)).fun_mul analyticAt_const

/-- Clear all poles along a one-dimensional analytic family by a uniform power
of the denominator; only its nonzero points require equality. -/
private lemma analyticClear (P : RawHD h d) (v : Dir h d) (θ n t d z : ℝ → ℝ)
    (an : ∀ x : ℝ, AnalyticAt ℝ θ x ∧ AnalyticAt ℝ n x ∧
      AnalyticAt ℝ t x ∧ AnalyticAt ℝ d x ∧ AnalyticAt ℝ z x) :
    ∃ (k : ℕ) (g : ℝ → ℝ), AnalyticOnNhd ℝ g univ ∧
      ∀ x : ℝ, d x ≠ 0 →
       g x = d x ^ k * eval (inp v (θ x) (n x) (t x) (z x / d x)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun _ => c, fun _ _ => analyticAt_const, by simp⟩
  | add p q hp hq =>
    obtain ⟨i,f,hf,ef⟩ := hp
    obtain ⟨j,g,hg,eg⟩ := hq
    refine ⟨i+j, fun x => d x^j * f x + d x^i * g x, ?_, ?_⟩
    · intro x hx
      have hd := (an x).2.2.2.1
      exact ((hd.fun_pow j).fun_mul (hf x hx)).fun_add ((hd.fun_pow i).fun_mul (hg x hx))
    · intro x hx
      dsimp only
      rw [ef x hx, eg x hx, map_add]
      ring
  | mul_X p i hp =>
    obtain ⟨j,g,hg,eg⟩ := hp
    by_cases hi : i = .inl 2
    · refine ⟨j+1, fun x => g x * z x, ?_, ?_⟩
      · intro x hx
        exact (hg x hx).fun_mul (an x).2.2.2.2
      · intro x hx
        dsimp only
        rw [eg x hx, map_mul, eval_X, hi]
        rw [show inp v (θ x) (n x) (t x) (z x / d x) (.inl 2) = z x / d x from rfl]
        field_simp
        ring
    · refine ⟨j, fun x => g x * inp v (θ x) (n x) (t x) 0 i, ?_, ?_⟩
      · intro x hx
        obtain ⟨hθ,hn,ht,_,_⟩ := an x
        exact (hg x hx).fun_mul (analyticInp v hθ hn ht analyticAt_const i)
      · intro x hx
        dsimp only
        rw [eg x hx, map_mul, eval_X, mul_assoc]
        congr 2
        rcases i with i | (i|i)
        · fin_cases i <;> first | rfl | exact False.elim (hi rfl)
        · rfl
        · rfl

private lemma analyticBranch {g : ℝ → ℝ → ℝ}
    (hg : ∃ P : Poly, ∀ a t, g a t = eval (point a t 0) P)
    {a t : ℝ → ℝ} {x : ℝ}
    (ha : AnalyticAt ℝ a x) (ht : AnalyticAt ℝ t x) :
    AnalyticAt ℝ (fun y => g (a y) (t y)) x := by
  obtain ⟨P,hP⟩ := hg
  simp only [hP]
  let f := fun y => point (a y) (t y) 0
  have H (i : Fin 3) : AnalyticAt ℝ (fun y => f y i) x := by
    unfold f point
    split_ifs
    · exact ha
    · exact ht
    · exact analyticAt_const
  change AnalyticAt ℝ (fun y => eval (f y) P) x
  clear hP
  induction P using MvPolynomial.induction_on with
  | C k => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.fun_mul (H i)

private def lnSeg (s e x : ℝ) := s + (e-s) * x
private lemma aSeg (s e x : ℝ) : AnalyticAt ℝ (lnSeg s e) x :=
  analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)

private lemma extended {P : RawHD h d} {r : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ∃ Q : Poly, ∀ a t, f a t = eval (point a t 0) Q) (hpat : BranchPatch r P f)
    (v : Dir h d) {θ : ℝ} (hθ : Real.cos θ ≠ 0) (n t : ℝ) :
    eval (inp v θ n t (f (Real.cos θ) t / (Real.cos θ)^r)) P = 0 := by
  obtain ⟨σ,τ,a₀,t₀,hs,ht,ha₀,h₁,hpat⟩ := hpat
  have cos0 : Real.cos (Real.arccos (σ*a₀)) = σ*a₀ := by
    have H : (σ*a₀)^2 < 1 := by rw [mul_pow, hs]; nlinarith
    apply Real.cos_arccos <;> nlinarith
  let Θ := lnSeg (Real.arccos (σ*a₀)) θ
  let N := lnSeg τ n
  let T := lnSeg (τ*t₀) t
  let A := fun x => Real.cos (Θ x)
  let Z := fun x => f (A x) (T x)
  let D := fun x => (A x)^r
  have aA : ∀ x, AnalyticAt ℝ A x :=
    fun x => Real.analyticAt_cos.comp (aSeg _ _ x)
  have aS : AnalyticAt ℝ (fun x => σ*A x) 0 := analyticAt_const.fun_mul (aA 0)
  have aY : AnalyticAt ℝ (fun x => τ*T x) 0 :=
    analyticAt_const.fun_mul (aSeg _ _ 0)
  have A0 : σ*A 0 = a₀ := by
    simp [A, Θ, lnSeg, cos0, ← mul_assoc, ← sq, hs]
  have Y0 : τ*T 0 = t₀ := by simp [T, lnSeg, ← mul_assoc, ← sq, ht]
  obtain ⟨k,g,hg,eg⟩ := analyticClear P v Θ N T D Z
    (fun x => ⟨aSeg _ _ x, aSeg _ _ x, aSeg _ _ x, (aA x).fun_pow r,
      analyticBranch hf (aA x) (aSeg _ _ x)⟩)
  have g0 : g =ᶠ[𝓝 0] (fun _ => 0) := by
    have happ : Tendsto (fun x => (σ*A x,τ*T x)) (𝓝 0) (𝓝 (a₀,t₀)) := by
      have hh := aS.continuousAt.prodMk_nhds aY.continuousAt
      simpa only [A0,Y0] using hh
    have ha : ∀ᶠ x in 𝓝 0, 0 < σ*A x :=
      continuousAt_const.eventually_lt aS.continuousAt (by simpa only [A0] using ha₀)
    have hN : ∀ᶠ x in 𝓝 0, 0 < τ*N x :=
      continuousAt_const.eventually_lt (continuousAt_const.mul (aSeg τ n 0).continuousAt)
        (by change 0 < τ * lnSeg τ n 0; simp [lnSeg, ← sq, ht])
    filter_upwards [happ.eventually hpat, ha, hN] with x hx hax hnx
    obtain ⟨hw,hna,hot⟩ := inorm v σ τ hs ht hax hnx (T x)
    have hd : D x ≠ 0 := pow_ne_zero r (right_ne_zero_of_mul hax.ne')
    rw [eg x hd]
    apply mul_eq_zero_of_right
    apply hx _ _ _ _ _ hw hna hot
    simp only [← mul_assoc, ← sq, hs, ht, one_mul]
    exact mul_div_cancel₀ _ hd
  have gz := hg.eq_of_eventuallyEq (fun _ _ => analyticAt_const) g0
  have h1 : D 1 ≠ 0 := by simpa [D, A, Θ, lnSeg] using pow_ne_zero r hθ
  have hfin := eg 1 h1
  rw [gz] at hfin
  have hzero := (mul_eq_zero.mp hfin.symm).resolve_left (pow_ne_zero _ h1)
  simpa [Z, D, A, Θ, N, T, lnSeg] using hzero

private lemma specialize (P : RawHD h d) (v : Dir h d) (θ n t : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ degreeOf (.inl 2) P ∧
       ∀ z, p.eval z = eval (inp v θ n t z) P := by
  let i : Idx h d := .inl 2
  let σ := (Equiv.optionSubtypeNe i).symm
  have hs : σ i = none := σ.apply_symm_apply none
  let g : {j // j ≠ i} → ℝ := fun j => inp v θ n t 0 j.val
  refine ⟨Polynomial.map (eval g) (optionEquivLeft ℝ _ (rename σ P)), ?_, ?_⟩
  · apply Polynomial.natDegree_map_le.trans
    rw [natDegree_optionEquivLeft]
    have hh := degreeOf_rename_of_injective (p := P) σ.injective i
    rw [hs] at hh
    exact hh.le
  · intro z
    rw [← optionEquivLeft_elim_eval, eval_rename]
    have H : ((fun x => Option.elim x z g) ∘ σ) = inp v θ n t z := by
      funext j
      obtain ⟨y,rfl⟩ := σ.symm.surjective j
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rcases y with _|⟨j,hj⟩
      · rfl
      · change inp v θ n t 0 j = inp v θ n t z j
        rcases j with j | (j|j)
        · fin_cases j <;> first | rfl | exact False.elim (hj rfl)
        · rfl
        · rfl
    rw [H]

/-- Distinct polynomial labels can be separated simultaneously at an admissible angle. -/
private lemma point_sep (g : Fin m → ℝ → ℝ → ℝ)
    (hpoly : ∀ i, ∃ P : Poly, ∀ a t, g i a t = eval (point a t 0) P)
    (hsep : ∀ i j, i ≠ j → ∃ a t, g i a t ≠ g j a t) :
    ∃ a t : ℝ, 0 < a ∧ a < 1 ∧ Function.Injective (fun i => g i a t) := by
  choose P hP using hpoly
  let R : Fin m → Poly := fun i =>
    eval₂Hom C (fun j : Fin 3 => if j = 2 then 0 else X j) (P i)
  have he (i : Fin m) (a t z : ℝ) : eval (point a t z) (R i) = g i a t := by
    rw [hP]
    exact erase_eval _ _ _ _
  let F : Fin m → Fin m → Poly := fun i j => if i=j then 1 else R i - R j
  let Q : Poly := ∏ i, ∏ j, F i j
  have hn : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
    by_cases hij : i = j
    · simp [F, hij]
    obtain ⟨a,t,h⟩ := hsep i j hij
    apply ne_of_apply_ne (eval (point a t 0))
    simpa only [F, if_neg hij, map_sub, he, map_zero, sub_ne_zero] using h
  by_contra! h
  apply hn
  apply MvPolynomial.funext_set (fun _ => Ioo 0 1) (fun _ => Ioo_infinite zero_lt_one)
  intro x hx
  have hs : ¬ Function.Injective (fun i => g i (x 0) (x 1)) :=
    h (x 0) (x 1) (hx 0 (mem_univ _)).1 (hx 0 (mem_univ _)).2
  unfold Function.Injective at hs
  push Not at hs
  obtain ⟨i,j,hij,hn⟩ := hs
  rw [map_zero,show x = point (x 0) (x 1) (x 2) by funext l; fin_cases l <;> rfl]
  simp only [Q, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  unfold F
  rw [if_neg hn, map_sub, he, he, sub_eq_zero]
  exact hij

private lemma cover (hd : 0 < d) (w : InputHD h d) (hw : ∀ i, 0 < w i) :
    ∃ (v : Dir h d) (θ n t : ℝ), w = inp v θ n t (w (.inl 2)) := by
  let p := w (.inl 0)
  let q : Transverse (h+1) := WithLp.toLp 2 (fun i => w (.inr (.inl i)))
  let b : Transverse d := WithLp.toLp 2 (fun i => w (.inr (.inr i)))
  have hp : 0 < p := hw _
  have hb : 0 < ‖b‖ := by
    apply norm_pos_iff.mpr
    intro he
    let j : Fin (2*d) := ⟨0, by omega⟩
    exact (hw (.inr (.inr j))).ne' (congrArg (fun b : Transverse d => b j) he)
  let a := Real.sqrt (p^2+‖q‖^2)
  let n := Real.sqrt (a^2+‖b‖^2)
  have ha : 0 < a := by unfold a; positivity
  have hn : 0 < n := by unfold n; positivity
  have aa : a^2 = p^2+‖q‖^2 := Real.sq_sqrt (by positivity)
  have nn : n^2 = a^2+‖b‖^2 := Real.sq_sqrt (by positivity)
  have ha1 : a/n ≤ 1 := by rw [div_le_iff₀ hn]; nlinarith
  let θ := Real.arccos (a/n)
  have hc : Real.cos θ = a/n := Real.cos_arccos (by linarith [div_pos ha hn]) ha1
  have hs : Real.sin θ = ‖b‖/n := by
    rw [show θ = Real.arccos (a/n) from rfl, Real.sin_arccos,
      show 1 - (a/n)^2 = (‖b‖/n)^2 by field_simp; linarith, Real.sqrt_sq (by positivity)]
  have hu : (p/a)^2 + ‖a⁻¹ • q‖^2 = 1 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow, sq_abs]
    field_simp
    linarith
  have hv : ‖‖b‖⁻¹ • b‖ = 1 := by simp [norm_smul,hb.ne']
  let v : Dir h d := ⟨p/a, a⁻¹ • q, ‖b‖⁻¹ • b, hu, hv⟩
  refine ⟨v,θ,n,w (.inl 1)/n,?_⟩
  dsimp only [inp,v]
  rw [hc, hs, mul_div_cancel₀ _ hn.ne', mul_div_cancel₀ _ hn.ne',
    mul_div_cancel₀ _ ha.ne', smul_inv_smul₀ ha.ne', smul_inv_smul₀ hb.ne', mul_div_cancel₀ _ hn.ne']
  funext i
  rcases i with i | (i|i)
  · fin_cases i <;> rfl
  · rfl
  · rfl

/-- Distinct normalized numerators on open patches, allowing the two signs,
give a lower bound for the degree in volume over the original coordinates. -/
theorem lower (hd : 0 < d) (r : ℕ) (Q : RawHD h d) (hq : Q ≠ 0)
    (g : Fin m → ℝ → ℝ → ℝ)
    (hpoly : ∀ i, ∃ P : Poly, ∀ a t, g i a t = eval (point a t 0) P)
    (hsep : ∀ i j, i ≠ j → ∃ a t, g i a t ≠ g j a t)
    (hpatch : ∀ i, BranchPatch r Q (g i)) : m ≤ degreeOf (.inl 2) Q := by
  by_contra! hdeg
  obtain ⟨a₀,t₀,ha₀,h₁,hsep'⟩ := point_sep g hpoly hsep
  apply hq
  apply MvPolynomial.funext_set (fun _ => Ioi 0) (fun _ => Ioi_infinite 0)
  intro w hw
  rw [map_zero]
  obtain ⟨v,θ,n,t,hw'⟩ := cover hd w (fun i => hw i (mem_univ _))
  let Θ := lnSeg (Real.arccos a₀) θ
  let T := lnSeg t₀ t
  let A := fun x => Real.cos (Θ x)
  let G := fun x => eval (inp v (Θ x) n (T x) (w (.inl 2))) Q
  have ha : A 0 = a₀ := by
    simp only [A, Θ, lnSeg, mul_zero, add_zero]
    apply Real.cos_arccos <;> linarith
  have ht : T 0 = t₀ := by simp [T, lnSeg]
  have hA : AnalyticAt ℝ A 0 := Real.analyticAt_cos.comp (aSeg _ _ _)
  have han : AnalyticOnNhd ℝ G univ := by
    intro x _
    exact analyticEval Q (analyticInp v (aSeg _ _ x) analyticAt_const (aSeg _ _ x) analyticAt_const)
  have hs : ∀ᶠ x in 𝓝 0, Function.Injective (fun i => g i (A x) (T x)) := by
    suffices h : ∀ᶠ x in 𝓝 0, ∀ i j, i ≠ j → g i (A x) (T x) ≠ g j (A x) (T x) by
      exact h.mono (fun x hx i j hij => Classical.byContradiction fun hne => hx i j hne hij)
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun _ h => (h hij).elim)
    have hc (i : Fin m) : ContinuousAt (fun x => g i (A x) (T x)) 0 :=
      (analyticBranch (hpoly i) hA (aSeg _ _ _)).continuousAt
    have H := ((hc i).sub (hc j)).eventually_ne (y := 0)
      (by simp only [ha, ht, sub_ne_zero]; exact fun h => hij (hsep' h))
    exact H.mono (fun _ hx _ => sub_ne_zero.mp hx)
  have h0 : G =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hA.continuousAt.eventually_ne (ha.symm ▸ ha₀.ne'), hs] with x hx hsep
    obtain ⟨p,hp,hpe⟩ := specialize Q v (Θ x) n (T x)
    let R : Fin m → ℝ := fun i => g i (A x) (T x) / A x ^ r
    have hi : Function.Injective R := by
      intro i j h
      exact hsep ((div_left_inj' (pow_ne_zero r hx)).mp h)
    have hr (i : Fin m) : p.eval (R i) = 0 := by
      rw [hpe]
      exact extended (hpoly i) (hpatch i) v hx n (T x)
    have hp0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hi hr
      (by rw [Fintype.card_fin]; exact lt_of_le_of_lt hp hdeg)
    dsimp only [G]
    rw [← hpe, hp0, Polynomial.eval_zero]
  have hz := congrFun (han.eq_of_eventuallyEq (fun _ _ => analyticAt_const) h0) 1
  simpa [G, Θ, T, lnSeg, ← hw'] using hz

#print axioms lower

end Arnold1987.AllDims
