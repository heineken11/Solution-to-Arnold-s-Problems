import LowDegreeSigns
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The two zero-free components below degree one

The positive cone is linearized by F ↦ F^(1/D). The negative cone is
obtained by reflection. The topology is compact-uniform convergence of all jets.
-/
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper

variable {D : ℝ} {F G u v : ℝ → ℝ}

theorem det_negate (D : ℝ) (F : ℝ → ℝ) (x : ℝ) : det D (-F) x = det D F x := by
  have hd : deriv (-F) = -(deriv F) := funext fun _ => deriv.neg
  simp only [det, Pi.neg_apply, hd, deriv.neg]
  ring

theorem Hyper.negate (h : Hyper D F) : Hyper D (-F) :=
  ⟨h.sm.neg, fun x => congrArg Neg.neg (h.per x),
    fun x => by rw [det_negate]; exact h.neg x⟩

theorem JoinedSmooth.negate (h : JoinedSmooth D F G) : JoinedSmooth D (-F) (-G) := by
  obtain ⟨γ,hγ,ha,hb,hc⟩ := h
  exact ⟨fun t => -γ t, hγ.neg, congrArg Neg.neg ha, congrArg Neg.neg hb,
    fun t => (hc t).negate⟩

/-- Curvature identity for the power transformation on positive functions. -/
theorem det_power (D : ℝ) (hu : ContDiff ℝ ∞ u) (hp : ∀ x, 0 < u x) (x : ℝ) :
    det D (fun s => u s ^ D) x =
      (D-1) * (D^2 * (u x ^ D)^2 / u x) * (deriv (deriv u) x + u x) := by
  have hd : deriv (fun s => u s ^ D) = (fun s => deriv u s * D * u s ^ (D-1)) :=
    funext fun s => ((diff hu s).rpow_const (p:=D) (Or.inl (hp s).ne')).deriv
  have he := (((diff (contDiff_infty_iff_deriv.mp hu).2 x).mul_const D).fun_mul
    ((diff hu x).rpow_const (p:=D-1) (Or.inl (hp x).ne'))).deriv
  unfold det
  rw [hd, he]
  dsimp only
  rw [Real.rpow_sub_one (hp x).ne' (D-1), Real.rpow_sub_one (hp x).ne' D]
  have hx := (hp x).ne'
  field_simp
  ring

theorem power_test (hd : D ≠ 0) (hD : D < 1)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x, 0 < u x) (x : ℝ) :
    det D (fun s => u s ^ D) x < 0 ↔ 0 < deriv (deriv u) x + u x := by
  rw [det_power D hu hp]
  have hn : (D-1) * (D^2 * (u x ^ D)^2 / u x) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hD) (div_pos
      (mul_pos (sq_pos_of_ne_zero hd) (sq_pos_of_pos (Real.rpow_pos_of_pos (hp _) _))) (hp _))
  constructor
  · intro h
    exact lt_of_not_ge fun k => h.not_ge (mul_nonneg_of_nonpos_of_nonpos hn.le k)
  · exact mul_neg_of_neg_of_pos hn

structure PositiveData (u : ℝ → ℝ) : Prop where
  sm : ContDiff ℝ ∞ u
  per : Periodic u (2*π)
  pos : ∀ x, 0 < u x
  curv : ∀ x, 0 < deriv (deriv u) x + u x

theorem to_positive_data (hd : D ≠ 0) (hD : D < 1) (hf : Hyper D F)
    (hp : ∀ x, 0 < F x) : PositiveData (fun s => F s ^ D⁻¹) := by
  let q (s : ℝ) := F s ^ D⁻¹
  have hq : ContDiff ℝ ∞ q := hf.sm.rpow_const_of_ne fun s => (hp s).ne'
  have hpos : ∀ s, 0 < q s := fun s => Real.rpow_pos_of_pos (hp s) _
  have hid : (fun s => q s ^ D) = F := funext fun s => Real.rpow_inv_rpow (hp s).le hd
  refine ⟨hq, fun x => by rw [hf.per], hpos, fun x => ?_⟩
  apply (power_test hd hD hq hpos x).mp
  rw [hid]
  exact hf.neg x

theorem PositiveData.hyper (hu : PositiveData u) (hd : D ≠ 0) (hD : D < 1) :
    Hyper D (fun s => u s ^ D) :=
  ⟨hu.sm.rpow_const_of_ne (fun s => (hu.pos s).ne'), fun x => by rw [hu.per],
    fun x => (power_test hd hD hu.sm hu.pos x).mpr (hu.curv x)⟩

theorem PositiveData.blended (hu : PositiveData u) (hv : PositiveData v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : PositiveData (blend t u v) := by
  refine ⟨(contDiff_const.mul hu.sm).add (contDiff_const.mul hv.sm),
    fun x => by simp only [blend,hu.per x,hv.per x],
    fun x => blend_pos ht (hu.pos x) (hv.pos x), ?_⟩
  intro x
  have hd : deriv (blend t u v) = blend t (deriv u) (deriv v) :=
    funext (blend_deriv t hu.sm hv.sm)
  rw [hd, blend_deriv t (contDiff_infty_iff_deriv.mp hu.sm).2
    (contDiff_infty_iff_deriv.mp hv.sm).2]
  unfold blend
  linarith [blend_pos ht (hu.curv x) (hv.curv x)]

theorem positive_path (hd : D ≠ 0) (hD : D < 1) (hf : Hyper D F) (hg : Hyper D G)
    (hp : ∀ x, 0 < F x) (hq : ∀ x, 0 < G x) : JoinedSmooth D F G := by
  let u := fun x => F x ^ D⁻¹
  let v := fun x => G x ^ D⁻¹
  have hu : PositiveData u := to_positive_data hd hD hf hp
  have hv : PositiveData v := to_positive_data hd hD hg hq
  have hpos (t : ℝ) := hu.blended hv (time_mem t)
  refine ⟨fun t x => (blend (time t) u v x) ^ D, ?_, ?_, ?_, fun t => (hpos t).hyper hd hD⟩
  · exact (blend_sm hu.sm hv.sm).rpow_const_of_ne fun w => ((hpos w.1).pos w.2).ne'
  · ext x
    simp [time,blend,u,Real.rpow_inv_rpow (hp x).le hd]
  · ext x
    simp [time,blend,v,Real.rpow_inv_rpow (hq x).le hd]

theorem negative_path (hd : D ≠ 0) (hD : D < 1) (hf : Hyper D F) (hg : Hyper D G)
    (hp : ∀ x, F x < 0) (hq : ∀ x, G x < 0) : JoinedSmooth D F G := by
  have h := positive_path hd hD hf.negate hg.negate
    (fun x => neg_pos.mpr (hp x)) (fun x => neg_pos.mpr (hq x))
  simpa only [neg_neg] using h.negate

theorem const_positive (hd : D ≠ 0) (hD : D < 1) : Hyper D (fun _ => 1) := by
  have h : PositiveData (fun _ => 1) :=
    ⟨contDiff_const, fun _ => rfl, fun _ => one_pos, fun x => by simp⟩
  simpa using h.hyper hd hD

theorem const_zero_turn (D c : ℝ) : turn D (fun _ => c) = 0 := by
  have hz : Z D (fun _ => c) = fun _ => (D*c : ℝ) * Complex.I := by
    funext x
    simp [Z]
  simp [turn, lift, hz]

theorem zero_free_turn (hd : D ≠ 0) (hD : D < 1) (hf : Hyper D F)
    (hn : ∀ x, F x ≠ 0) : turn D F = 0 := by
  have hm : ∃ c : ℝ, Hyper D (fun _ => c) ∧ JoinedSmooth D F (fun _ => c) := by
    rcases sign_dichotomy hf.sm.continuous hn with h | h
    · exact ⟨1, const_positive hd hD, positive_path hd hD hf (const_positive hd hD) h
        (fun _ => one_pos)⟩
    · exact ⟨-1,(const_positive hd hD).negate,
        negative_path hd hD hf (const_positive hd hD).negate h (fun _ => neg_one_lt_zero)⟩
  obtain ⟨c,hc,h⟩ := hm
  let f : Space D := ⟨F,hf⟩
  let g : Space D := ⟨fun _ => c,hc⟩
  have hm' : g ∈ connectedComponent f := mem_of_smooth h
  have he := le_antisymm (turn_le isPreconnected_connectedComponent mem_connectedComponent hm')
    (turn_le isPreconnected_connectedComponent hm' mem_connectedComponent)
  exact he.trans (const_zero_turn D c)

theorem low_zero_iff (hd : D ≠ 0) (hD : D < 1) (hf : Hyper D F) :
    turn D F = 0 ↔ ∀ x, F x ≠ 0 := by
  refine ⟨?_,zero_free_turn hd hD hf⟩
  intro ht x hx
  rcases hd.lt_or_gt with h|h
  · exact (hf.turn_negative h hx).ne ht
  · exact hf.no_root h hD x hx

theorem zero_free_component (hd : D ≠ 0) (hD : D < 1) (f g : Space D)
    (hn : ∀ x, f.fn x ≠ 0) :
    g ∈ connectedComponent f ↔
      ((∀ x, 0 < f.fn x) ∧ (∀ x, 0 < g.fn x)) ∨
      ((∀ x, f.fn x < 0) ∧ (∀ x, g.fn x < 0)) := by
  constructor
  · intro h
    have hz (u : Space D) (hu : u ∈ connectedComponent f) : ∀ x, u.fn x ≠ 0 := by
      have he := le_antisymm (turn_le isPreconnected_connectedComponent mem_connectedComponent hu)
        (turn_le isPreconnected_connectedComponent hu mem_connectedComponent)
      exact (low_zero_iff hd hD u.hyp).mp (he.symm.trans (zero_free_turn hd hD f.hyp hn))
    have hc : Continuous (fun w : Space D => w.fn 0) :=
      (cont_jet 0).comp (continuous_id.prodMk continuous_const)
    have hne (a b : Space D) (ha : a ∈ connectedComponent f) (hb : b ∈ connectedComponent f)
        (hna : a.fn 0 < 0) (hpb : 0 < b.fn 0) : False := by
      obtain ⟨u,hu,he⟩ := isPreconnected_connectedComponent.intermediate_value
        ha hb hc.continuousOn (show (0:ℝ) ∈ Icc (a.fn 0) (b.fn 0) from ⟨hna.le,hpb.le⟩)
      exact hz u hu 0 he
    rcases sign_dichotomy f.hyp.sm.continuous hn with h₁|h₁ <;>
      rcases sign_dichotomy g.hyp.sm.continuous (hz g h) with h₂|h₂
    · exact Or.inl ⟨h₁,h₂⟩
    · exact (hne g f h mem_connectedComponent (h₂ 0) (h₁ 0)).elim
    · exact (hne f g mem_connectedComponent h (h₁ 0) (h₂ 0)).elim
    · exact Or.inr ⟨h₁,h₂⟩
  · rintro (⟨hf,hg⟩|⟨hf,hg⟩)
    · exact mem_of_smooth (positive_path hd hD f.hyp g.hyp hf hg)
    · exact mem_of_smooth (negative_path hd hD f.hyp g.hyp hf hg)

theorem components_between_zero_one (hd : 0 < D) (hD : D < 1) (f g : Space D) :
    g ∈ connectedComponent f ↔
      ((∀ x, 0 < f.fn x) ∧ (∀ x, 0 < g.fn x)) ∨
      ((∀ x, f.fn x < 0) ∧ (∀ x, g.fn x < 0)) :=
  zero_free_component hd.ne' hD f g (f.hyp.no_root hd hD)

#print axioms components_between_zero_one
#print axioms zero_free_component
#print axioms low_zero_iff
end ArnoldHyper
