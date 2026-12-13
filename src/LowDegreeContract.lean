import LowDegreeJets
import Mathlib.Topology.Homotopy.Contractible

/-! # Contractibility of the two zero-free sign components

The homotopy is continuous in all angular derivatives, including dependence
on the initial profile. Both signs are treated at once by taking c = ±1.
-/
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper

variable {D c : ℝ} {F : ℝ → ℝ}

def SignSpace (D c : ℝ) := {f : Space D // ∀ x, 0 < c * f.fn x}

instance signSpaceTopology : TopologicalSpace (SignSpace D c) :=
  inferInstanceAs (TopologicalSpace {f : Space D // ∀ x, 0 < c * f.fn x})

theorem Hyper.reflect (h : Hyper D F) (hc : c = 1 ∨ c = -1) :
    Hyper D (fun x => c * F x) := by
  rcases hc with rfl|rfl
  · simpa using h
  · simpa only [neg_one_mul] using h.negate

theorem sign_component (hd : D ≠ 0) (hD : D < 1) (hc : c = 1 ∨ c = -1)
    (f : Space D) (hf : ∀ x, 0 < c * f.fn x) :
    connectedComponent f = {g : Space D | ∀ x, 0 < c * g.fn x} := by
  have hn : ∀ x, f.fn x ≠ 0 := by
    intro x h
    simpa [h] using hf x
  ext g
  rw [zero_free_component hd hD _ _ hn, Set.mem_setOf_eq]
  rcases hc with rfl|rfl
  · simp only [one_mul] at hf ⊢
    exact ⟨fun h => h.elim And.right (fun k => ((hf 0).not_ge (k.1 0).le).elim),
      fun h => Or.inl ⟨hf,h⟩⟩
  · simp only [neg_one_mul, neg_pos] at hf ⊢
    exact ⟨fun h => h.elim (fun k => ((hf 0).not_ge (k.1 0).le).elim) And.right,
      fun h => Or.inr ⟨hf,h⟩⟩

/-- Both sign components contract to their constant profiles in the
compact-uniform topology on all derivatives. -/
theorem sign_contractible (hd : D ≠ 0) (hD : D < 1) (hc : c = 1 ∨ c = -1) :
    ContractibleSpace (SignSpace D c) := by
  let S := {f : Space D // ∀ x, 0 < c * f.fn x}
  change ContractibleSpace S
  let T := unitInterval × S
  have hc' : c * c = 1 := by rcases hc with rfl|rfl <;> norm_num
  have hbase : Hyper D (fun _ => c) := by
    simpa only [mul_one] using (const_positive hd hD).reflect hc
  let base : S := ⟨⟨fun _ => c,hbase⟩,fun _ => show 0 < c*c by rw [hc']; exact one_pos⟩
  let p : T → Space D := fun s => s.2.val
  have hp : Continuous p := continuous_subtype_val.comp continuous_snd
  let raw : T → ℝ → ℝ := fun s x => c * (p s).fn x
  have hr : ∀ s x, 0 < raw s x := fun s => s.2.property
  have hrj : Jets raw := by
    have hj : Jets (fun s => (p s).fn) :=
      ⟨fun s => (p s).hyp.sm,
      fun n => (cont_jet n).comp ((hp.comp continuous_fst).prodMk continuous_snd)⟩
    exact (Jets.const (a := fun _ => c) continuous_const).mul hj
  let q : T → ℝ → ℝ := fun s x => (raw s x) ^ D⁻¹
  have hq : ∀ s, PositiveData (q s) :=
    fun s => to_positive_data hd hD ((p s).hyp.reflect hc) (hr s)
  have ho : PositiveData (fun _ => 1) :=
    ⟨contDiff_const, fun _ => rfl, fun _ => one_pos, fun x => by simp⟩
  let b : T → ℝ → ℝ := fun s => blend s.1 (q s) (fun _ => 1)
  have hb (s : T) : PositiveData (b s) := (hq s).blended ho s.1.property
  have hbj : Jets b := by
    have ht : Continuous (fun s : T => (s.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((Jets.const (continuous_const.sub ht)).mul (hrj.power hr D⁻¹)).add
      ((Jets.const ht).mul (Jets.const continuous_const))
  let r : T → Space D :=
    fun s => ⟨fun x => c * b s x ^ D, ((hb s).hyper hd hD).reflect hc⟩
  have hrcont : Continuous r := by
    apply Jets.intoSpace
    exact (Jets.const (a := fun _ => c) continuous_const).mul
      (hbj.power (fun s => (hb s).pos) D)
  have hrs (s : T) (x : ℝ) : 0 < c * (r s).fn x := by
    change 0 < c * (c * b s x ^ D)
    rw [← mul_assoc, hc', one_mul]
    exact Real.rpow_pos_of_pos ((hb s).pos x) _
  let f : T → S := fun s => ⟨r s, hrs s⟩
  have hfc : Continuous f := hrcont.subtype_mk hrs
  apply (contractible_iff_id_nullhomotopic S).mpr
  refine ⟨base, ⟨{ toFun := f, continuous_toFun := hfc, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro s
    apply Subtype.ext
    apply Space.ext
    ext x
    change c * (blend (0:ℝ) (q (0,s)) (fun _ => 1) x) ^ D = s.val.fn x
    simp only [blend, sub_zero, one_mul, zero_mul, add_zero, q]
    rw [Real.rpow_inv_rpow (hr (0,s) x).le hd]
    change c * (c * s.val.fn x) = _
    rw [← mul_assoc, hc', one_mul]
  · intro s
    apply Subtype.ext
    apply Space.ext
    ext x
    change c * (blend (1:ℝ) (q (1,s)) (fun _ => 1) x) ^ D = c
    simp [blend]

#print axioms sign_component
#print axioms sign_contractible
end ArnoldHyper
