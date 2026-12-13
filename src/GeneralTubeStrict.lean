import GeneralTubeAllVolume

/-! Strict inequalities from open subsets of the tube, and complementarity of
opposite sides by two applications of Fubini to the cutting plane. -/
noncomputable section
namespace Arnold1987.AllDims
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {h d : ℕ}

private lemma band_pos {e : ℝ} (he : 0 < e) (a : ℝ) (b : Transverse d)
    (S : Set (XY h d)) (hS : S ⊆ tubeAll h d e) (P : Set ℝ)
    (hP : IsOpen P) (hs : ∀ w ∈ tubeAll h d e, a*w.1.1 + ⟪b,w.2⟫ ∈ P → w ∈ S)
    (v : ℝ) (hv : (|v|-1)^2 < e^2) (hp : a*v ∈ P) : 0 < volume.real S := by
  let U := {w : XY h d | (Real.sqrt (w.1.1^2 + ‖w.1.2‖^2)-1)^2 + ‖w.2‖^2 < e^2} ∩
    ((fun w => a*w.1.1 + ⟪b,w.2⟫) ⁻¹' P)
  have ho : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact hP.preimage (by fun_prop)
  have hx : U.Nonempty := by
    refine ⟨((v,0),0),?_⟩
    simp [U, Real.sqrt_sq_eq_abs, hv, hp]
  have hu : U ⊆ S := by
    intro w hw
    exact hs w (show (Real.sqrt (w.1.1^2 + ‖w.1.2‖^2)-1)^2 + ‖w.2‖^2 < e^2 from hw.1).le hw.2
  exact ENNReal.toReal_pos ((ho.measure_pos volume hx).trans_le (measure_mono hu)).ne'
    (measure_ne_top_of_subset hS (tubeAll_compact h d he).measure_lt_top.ne)

theorem cut_triple (h : ℕ) {d : ℕ} {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (b : Transverse d) (_hu : (e/4)^2+‖b‖^2=1) :
    0 < cutAll e (e/4) (0 : Transverse (h+1)) b (-(e/4)) ∧
    cutAll e (e/4) (0 : Transverse (h+1)) b (-(e/4)) <
      cutAll e (e/4) (0 : Transverse (h+1)) b (e/4) ∧
    cutAll e (e/4) (0 : Transverse (h+1)) b (e/4) < volume.real (tubeAll h d e) := by
  let S (c : ℝ) := tubeAll h d e ∩ {w | (e/4)*w.1.1 + ⟪b,w.2⟫ ≤ c}
  have hk (c : ℝ) : IsCompact (S c) :=
    (tubeAll_compact h d he).inter_right (isClosed_le (by fun_prop) continuous_const)
  have hs : S (-(e/4)) ⊆ S (e/4) := fun _ hx => ⟨hx.1, le_trans hx.2 (show -(e/4) ≤ e/4 by linarith)⟩
  simp only [cutAll, inner_zero_left, add_zero]
  change 0 < volume.real (S (-(e/4))) ∧ volume.real (S (-(e/4))) < volume.real (S (e/4)) ∧
    volume.real (S (e/4)) < volume.real (tubeAll h d e)
  refine ⟨?_,?_,?_⟩
  · apply band_pos he (e/4) b (S (-(e/4))) inter_subset_left (Iio (-(e/4))) isOpen_Iio
      (fun _ hw hp => ⟨hw,(mem_Iio.mp hp).le⟩) (-(1+e/2))
    · rw [abs_neg, abs_of_pos (by linarith)]; nlinarith
    · rw [mem_Iio]; nlinarith
  · rw [← sub_pos, ← measureReal_diff hs (hk _).measurableSet (hk _).measure_lt_top.ne]
    apply band_pos he (e/4) b _ (diff_subset.trans inter_subset_left)
      (Ioo (-(e/4)) (e/4)) isOpen_Ioo
      (fun _ hw hp => ⟨⟨hw,hp.2.le⟩,fun h => hp.1.not_ge h.2⟩) (1-e/2)
    · rw [abs_of_pos (by linarith)]; nlinarith
    · rw [mem_Ioo]; constructor <;> nlinarith
  · rw [← sub_pos, ← measureReal_diff (show S (e/4) ⊆ tubeAll h d e from inter_subset_left)
      (hk _).measurableSet (tubeAll_compact h d he).measure_lt_top.ne]
    apply band_pos he (e/4) b _ diff_subset (Ioi (e/4)) isOpen_Ioi
      (fun _ hw hp => ⟨hw,fun h => (mem_Ioi.mp hp).not_ge h.2⟩) (1+e/2)
    · rw [abs_of_pos (by linarith)]; nlinarith
    · rw [mem_Ioi]; nlinarith

theorem plane_null (h : ℕ) (a t : ℝ) (ha : 0<a) (b : Transverse d) :
    volume {w : XY h d | a*w.1.1+⟪b,w.2⟫ = t} = 0 := by
  let P := {w : XY h d | a*w.1.1+⟪b,w.2⟫ = t}
  have hp : MeasurableSet P := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  change volume P = 0
  rw [Measure.volume_eq_prod (ℝ × Transverse (h+1)) (Transverse d),Measure.prod_apply_symm hp]
  suffices hh : ∀ y : Transverse d, volume ((fun x => (x,y)) ⁻¹' P) = 0 by simp [hh]
  intro y
  have hh : MeasurableSet ((fun x => (x,y)) ⁻¹' P) := hp.preimage (by fun_prop)
  rw [Measure.volume_eq_prod ℝ (Transverse (h+1)), Measure.prod_apply_symm hh]
  have hz (z : Transverse (h+1)) :
      volume ((fun x => (x,z)) ⁻¹' ((fun x => (x,y)) ⁻¹' P)) = 0 := by
    apply measure_mono_null _ (measure_singleton ((t-⟪b,y⟫)/a))
    intro x hx
    change a*x+⟪b,y⟫=t at hx
    rw [Set.mem_singleton_iff, eq_div_iff ha.ne']
    linarith
  simp [hz]

theorem cut_complement (h : ℕ) {d : ℕ} {e : ℝ} (he : 0 < e) (_he1 : e < 1)
    (a t : ℝ) (ha : 0<a) (b : Transverse d) :
    cutAll e a (0 : Transverse (h+1)) b t +
      upperAll e a (0 : Transverse (h+1)) b t = volume.real (tubeAll h d e) := by
  let L := tubeAll h d e ∩ {w | a*w.1.1+⟪b,w.2⟫ ≤ t}
  let U := tubeAll h d e ∩ {w | t ≤ a*w.1.1+⟪b,w.2⟫}
  have hl : IsCompact L := (tubeAll_compact h d he).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have hu : IsCompact U := (tubeAll_compact h d he).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hd : AEDisjoint volume L U := by
    apply measure_mono_null _ (plane_null h a t ha b)
    exact fun _ hx => le_antisymm hx.1.2 hx.2.2
  have heq : L ∪ U = tubeAll h d e := by
    ext w
    simp only [L, U, mem_union, mem_inter_iff, mem_setOf_eq, ← and_or_left, le_total, and_true]
  simp only [cutAll, upperAll, inner_zero_left, add_zero]
  change volume.real L + volume.real U = _
  rw [← measureReal_union₀ hu.measurableSet.nullMeasurableSet hd hl.measure_lt_top.ne
    hu.measure_lt_top.ne, heq]

#print axioms cut_triple
#print axioms cut_complement
end Arnold1987.AllDims
