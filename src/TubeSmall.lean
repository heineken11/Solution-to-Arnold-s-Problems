import TubeSmallDefs
import TubeIdentities
import TubeUniversalDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace Arnold1987.AllDims
open MvPolynomial Set Filter Topology
variable {h d : ℕ} {e : ℝ}

private lemma sqrtAnalytic {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  apply (((analyticAt_log hx).fun_mul (analyticAt_const (v := (1:ℝ)/2))).rexp).congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact ((Real.sqrt_eq_rpow y).trans (Real.rpow_def_of_pos hy _)).symm

private lemma projection {ι : Type} [Fintype ι] (i : ι) (x : ι → ℝ) :
    AnalyticAt ℝ (fun y : ι → ℝ => y i) x :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ => ℝ) i).analyticAt x

private lemma norm_sq_comp {ι : Type} [Fintype ι] (b : (ι → ℝ) → Transverse d)
    (x : ι → ℝ) (hb : ∀ i, AnalyticAt ℝ (fun y => b y i) x) :
    AnalyticAt ℝ (fun y => ‖b y‖^2) x := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  exact Finset.analyticAt_fun_sum _ (fun i _ => (hb i).fun_pow 2)

private lemma cap_only (P : Caps h d e) (he : 0 < e) (he1 : e < 1)
    (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c : ℝ)
    (hn : 0 < normAll p q b) (ha : 0 < aAll p q b)
    (hl : -e < c/normAll p q b + aAll p q b)
    (hu : c/normAll p q b + aAll p q b < e)
    (ho : c/normAll p q b - aAll p q b < -e) :
    aAll p q b ^ (2*h+1) * cutAll e p q b c =
      P.M (aAll p q b) (c/normAll p q b) := by
  rw [P.cut he he1 p q b c hn ha,value,part,part,if_neg hl.not_ge,if_neg hu.not_ge,
    if_pos (show c/normAll p q b + -aAll p q b ≤ -e from ho.le), sub_zero]

private def capN (x : Param h d → ℝ) := normAll (axialP x) (firstQ x) (secondB x)
private def capA (x : Param h d → ℝ) := aAll (axialP x) (firstQ x) (secondB x)
private def capT (x : Param h d → ℝ) := offsetC x / capN x

private lemma cap_analytic {x : Param h d → ℝ} (hn : 0 < capN x) (ha : 0 < capA x) :
    AnalyticAt ℝ capN x ∧ AnalyticAt ℝ capA x ∧ AnalyticAt ℝ capT x := by
  let f := fun y : Param h d → ℝ => (axialP y)^2+‖firstQ y‖^2
  have hf : AnalyticAt ℝ f x := ((projection (ι:=Param h d) (.inl 0) x).fun_pow 2).fun_add
    (norm_sq_comp firstQ x (fun i => projection (ι:=Param h d) (.inr (.inl i)) x))
  have hg := hf.fun_add (norm_sq_comp secondB x (fun i => projection (ι:=Param h d) (.inr (.inr i)) x))
  have hn' : 0 < f x + ‖secondB x‖^2 := Real.sqrt_pos.mp hn
  have hf' : 0 < f x := Real.sqrt_pos.mp ((div_pos_iff_of_pos_right hn).mp ha)
  have hN : AnalyticAt ℝ capN x := (sqrtAnalytic hn').comp (f := fun y => f y + ‖secondB y‖^2) hg
  exact ⟨hN, ((sqrtAnalytic hf').comp hf).fun_div hN hn.ne',
    (projection (ι:=Param h d) (.inl 1) x).fun_div hN hn.ne'⟩

private lemma small_open (h d : ℕ) (e : ℝ) : IsOpen (smallCap (h:=h) (d:=d) e) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨hn,ha,hl,hr,ho⟩ := hx
  obtain ⟨hN,hA,hT⟩ := cap_analytic hn ha
  have hc := (hT.fun_add hA).continuousAt
  have hd := (hT.fun_sub hA).continuousAt
  have h : ∀ᶠ y in 𝓝 x, 0 < capN y ∧ 0 < capA y ∧
        -e < capT y + capA y ∧ capT y + capA y < e ∧ capT y - capA y < -e :=
    (continuousAt_const.eventually_lt hN.continuousAt hn).and
      ((continuousAt_const.eventually_lt hA.continuousAt ha).and
       ((continuousAt_const.eventually_lt hc hl).and
       ((hc.eventually_lt continuousAt_const hr).and
        (hd.eventually_lt continuousAt_const ho))))
  exact h

private lemma small_nonempty (h d : ℕ) (he : 0 < e) (he1 : e < 1) :
    (smallCap (h:=h) (d:=d) e).Nonempty := by
  let x : Param h d → ℝ := Sum.elim (fun i => if i=0 then 1 else -1) (fun _ => 0)
  have hq : firstQ x = 0 := by ext i; rfl
  have hb : secondB x = 0 := by ext i; rfl
  refine ⟨x,?_⟩
  simp only [smallCap,mem_setOf_eq,hq,hb,show axialP x = 1 from rfl,show offsetC x = -1 from rfl]
  norm_num [normAll,aAll]
  constructor <;> linarith

theorem small_real (h : ℕ) {d : ℕ} (hd : 0 < d) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    (smallCap (h:=h) (d:=d) e).Nonempty ∧ IsOpen (smallCap (h:=h) (d:=d) e) ∧
    AnalyticOnNhd ℝ (volumeFn e) (smallCap (h:=h) (d:=d) e) ∧
    ∃ Q : RawHD h d, Q ≠ 0 ∧ degreeOf (.inl 2) Q ≤ 4 ∧
      ∀ x ∈ smallCap e, eval (attachZ x (volumeFn e x)) Q = 0 := by
  obtain ⟨P⟩ := existence h hd he
  have H (x : Param h d → ℝ) (hx : x ∈ smallCap e) :
      capA x ^ (2*h+1) * volumeFn e x = P.M (capA x) (capT x) :=
    cap_only P he he1 _ _ _ _ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
  have hop := small_open h d e
  refine ⟨small_nonempty h d he he1, hop, ?_, ?_⟩
  · intro x hx
    obtain ⟨_,hA,hT⟩ := cap_analytic (x:=x) hx.1 hx.2.1
    have hm : AnalyticAt ℝ (fun y => P.M (capA y) (capT y)) x :=
      (P.mp.analytic _ (mem_univ _)).comp (hA.prod hT)
    apply (hm.fun_div (hA.fun_pow (2*h+1)) (pow_ne_zero _ hx.2.1.ne')).congr
    filter_upwards [hop.eventually_mem hx] with y hy
    rw [← H y hy,mul_div_cancel_left₀ _ (pow_ne_zero _ (show capA y ≠ 0 from hy.2.1.ne'))]
  · obtain ⟨p,hp⟩ := P.mp
    obtain ⟨Q,hq,hdeg,kill⟩ := quartic h d (2*h+1) ⟨h,rfl⟩ p
    refine ⟨Q,hq,hdeg,?_⟩
    intro x hx
    rw [attachZ_vec]
    apply kill _ _ _ (vec_fits _ _ _ _ _ hx.1)
    intro _
    exact (H x hx).trans (hp _ _)

#print axioms small_real

end Arnold1987.AllDims
