import LowProduct
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper

/-- Interpolation through configurations of distinct ordered roots. -/
theorem profile_join {D : ℝ} (hd : D < 0) {m : ℕ} (hm : 0 < m)
    (u v : Fin (2*m) → ℝ) (hu : StrictMono u) (hv : StrictMono v)
    (hw : ∀ i, u i ∈ Ioo (0:ℝ) (2*π)) (hz : ∀ i, v i ∈ Ioo (0:ℝ) (2*π)) :
    JoinedSmooth D (profile u) (profile v) := by
  let w (t : ℝ) (i : Fin (2*m)) := (1-time t)*u i + time t*v i
  have hw' (t : ℝ) : StrictMono (w t) := by
    intro i j hij
    have hh := blend_pos (time_mem t) (sub_pos.mpr (hu hij)) (sub_pos.mpr (hv hij))
    unfold w
    linarith
  have hz' (t : ℝ) (i : Fin (2*m)) : w t i ∈ Ioo (0:ℝ) (2*π) := by
    refine ⟨blend_pos (time_mem t) (hw i).1 (hz i).1,?_⟩
    have hh := blend_pos (time_mem t) (sub_pos.mpr (hw i).2) (sub_pos.mpr (hz i).2)
    unfold w
    linarith
  refine ⟨fun t => profile (w t),?_,?_,?_,fun t =>
    (sorted_product hd hm (w t) (hw' t) (hz' t)).1⟩
  · apply contDiff_prod (t := Finset.univ)
      (f := fun i (p : ℝ × ℝ) => Real.sin ((p.2 - w p.1 i)/2))
    intro i _
    have ht := time_sm.comp (contDiff_fst (F := ℝ))
    exact (contDiff_snd.sub (((contDiff_const.sub ht).mul contDiff_const).add
      (ht.mul contDiff_const)) |>.div_const _).sin
  · simp [w,time]
  · simp [w,time]

#print axioms profile_join
end ArnoldHyper
