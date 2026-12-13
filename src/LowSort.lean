import LowInterpolate
import LowDegreeExamples
import HyperbolicRoots
import Mathlib.Data.Finset.Sort

/-! # Reduction of the negative-degree case to ordered configurations
of an even number of simple roots -/
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {F G : ℝ → ℝ} {m : ℕ}

theorem roots_global (hf : Hyper D F) (hg : Hyper D G)
    (hz : roots F 0 = roots G 0) : ∀ x, F x = 0 ↔ G x = 0 := by
  intro x
  obtain ⟨k,hk⟩ := (existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) x 0).exists
  have he : x - k • (2*π) ∈ roots F 0 ↔ x - k • (2*π) ∈ roots G 0 := by rw [hz]
  simpa only [roots, mem_setOf_eq, hk, true_and, (hf.per.zsmul k).sub_eq,
    (hg.per.zsmul k).sub_eq] using he

theorem Hyper.translated (hf : Hyper D F) (s : ℝ) : Hyper D (fun x => F (x+s)) := by
  refine ⟨hf.sm.comp (contDiff_id.add contDiff_const), ?_, fun x => ?_⟩
  · intro x
    dsimp; rw [add_right_comm, hf.per]
  · have hd : deriv (fun x => F (x+s)) = fun x => deriv F (x+s) :=
      funext (deriv_comp_add_const F s)
    unfold det
    rw [hd,deriv_comp_add_const]
    exact hf.neg (x+s)

theorem translate_path (hf : Hyper D F) (s : ℝ) : JoinedSmooth D F (fun x => F (x+s)) := by
  refine ⟨fun t x => F (x+t*s), ?_, ?_, ?_, fun t => hf.translated _⟩
  · exact hf.sm.comp (contDiff_snd.add (contDiff_fst.mul contDiff_const))
  · simp
  · simp

theorem positive_somewhere (hf : Hyper D F) {x : ℝ} (hz : F x = 0) :
    ∃ y, 0 < F y := by
  by_contra! h
  have hm : IsLocalMax F x := Eventually.of_forall fun y => (h y).trans hz.ge
  exact hf.simple hz hm.deriv_eq_zero

theorem turn_equal (f g : Space D) (h : g ∈ connectedComponent f) :
    turn D f.fn = turn D g.fn :=
  le_antisymm (turn_le isPreconnected_connectedComponent mem_connectedComponent h)
    (turn_le isPreconnected_connectedComponent h mem_connectedComponent)

theorem sorted_roots (hp : 0 < F 0) (hm : 0 < m) (he : (roots F 0).ncard = 2*m) :
    ∃ v : Fin (2*m) → ℝ, StrictMono v ∧ (∀ i, v i ∈ Ioo (0:ℝ) (2*π)) ∧
      roots F 0 = Set.range v := by
  have hfin := Set.finite_of_ncard_ne_zero (show (roots F 0).ncard ≠ 0 by rw [he]; omega)
  have hc : hfin.toFinset.card = 2*m := (Set.ncard_eq_toFinset_card _ hfin).symm.trans he
  refine ⟨hfin.toFinset.orderEmbOfFin hc, (hfin.toFinset.orderEmbOfFin hc).strictMono, ?_, ?_⟩
  · intro i
    have hh : hfin.toFinset.orderEmbOfFin hc i ∈ roots F 0 :=
      hfin.mem_toFinset.mp (hfin.toFinset.orderEmbOfFin_mem hc i)
    obtain ⟨⟨hl,hu⟩,hz⟩ := hh
    exact ⟨hl.lt_of_ne (by intro h; rw [← h] at hz; exact hp.ne' hz),
      by simpa only [zero_add] using hu⟩
  · rw [Finset.range_orderEmbOfFin, hfin.coe_toFinset]

theorem sorted_transfer (hd : D < 0) (f : Space D) (hm : 0 < m)
    (he : turn D f.fn = -((m:ℝ)*(2*π))) :
    ∃ (g : Space D) (v : Fin (2*m) → ℝ), g ∈ connectedComponent f ∧
      0 < g.fn 0 ∧ StrictMono v ∧ (∀ i, v i ∈ Ioo (0:ℝ) (2*π)) ∧
      roots g.fn 0 = Set.range v := by
  have hroots (u : Space D) (hu : turn D u.fn = -((m:ℝ)*(2*π))) :
      (roots u.fn 0).ncard = 2*m := by
    have hh := count_roots_negative u.hyp hd (m:=m) (by exact_mod_cast hu) 0
    rw [hh]
    omega
  obtain ⟨x, _, hz⟩ := Set.nonempty_of_ncard_ne_zero (show (roots f.fn 0).ncard ≠ 0 by
    rw [hroots f he]; omega)
  obtain ⟨s,hs⟩ := positive_somewhere f.hyp hz
  let g : Space D := ⟨fun x => f.fn (x+s), f.hyp.translated s⟩
  have hg : g ∈ connectedComponent f := mem_of_smooth (translate_path f.hyp s)
  have hp : 0 < g.fn 0 := by change 0 < f.fn (0+s); rwa [zero_add]
  obtain ⟨v,hv,hw,hr⟩ := sorted_roots hp hm (hroots g ((turn_equal f g hg).symm.trans he))
  exact ⟨g,v,hg,hp,hv,hw,hr⟩

theorem negative_turn_form (hd : D < 0) (f : Space D) (he : turn D f.fn ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ turn D f.fn = -((n:ℝ)*(2*π)) := by
  obtain ⟨m,hm⟩ := turn_integral f.hyp
  have hn := (f.hyp.low_turn (by linarith : D < 1)).lt_of_ne he
  rw [hm] at hn
  have hmi : m < 0 := by
    by_contra! h
    exact hn.not_ge (mul_nonneg (by exact_mod_cast h) (by positivity))
  refine ⟨(-m).toNat, by omega, ?_⟩
  have hi : (((-m).toNat):ℝ) = -(m:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hmi.le)
  rw [hm,hi,neg_mul,neg_neg]

#print axioms sorted_transfer
end ArnoldHyper
