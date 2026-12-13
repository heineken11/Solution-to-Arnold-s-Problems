import LowFamilies
import LowProfile
import LowProfileShift

/-! # Continuous division as the common zeros move -/
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {S : Type} [TopologicalSpace S] {f g : S → ℝ → ℝ} {a : S → ℝ}
  {D : ℝ} {m : ℕ}

theorem ratio_jets (hf : Jets f) (hg : Jets g)
    (hF : ∀ s, Hyper D (f s)) (hG : ∀ s, Hyper D (g s))
    (hz : ∀ s x, f s x = 0 ↔ g s x = 0)
    (ha : ∀ s x, f s x = 0 → ∃ a : S → ℝ, Continuous a ∧ a s = x ∧ ∀ t, f t (a t) = 0) :
    Jets (fun s => ratio (g s) (f s)) := by
  refine ⟨fun s => smooth_ratio (hF s) (hG s) (hz s),fun n => continuous_iff_continuousAt.mpr ?_⟩
  intro p
  by_cases hp : f p.1 p.2 = 0
  · obtain ⟨a,hc,he,hr⟩ := ha _ _ hp
    have hn : secant (f p.1) (a p.1) 0 p.2 ≠ 0 := by
      rw [he,secant_self]
      exact (hF _).simple hp
    refine (hg.secants hc).quotient_jet (hf.secants hc) p hn
      (r:=fun s => ratio (g s) (f s)) ?_ n
    have hcont : Continuous (fun q : S × ℝ => secant (f q.1) (a q.1) 0 q.2) :=
      (hf.secants hc).ct 0
    filter_upwards [hcont.continuousAt.eventually_ne hn] with q hq
    by_cases h : q.2 = a q.1
    · simp [ratio, h, hr, secant_self]
    have hn' := sub_ne_zero.mpr h
    have hf' : f q.1 q.2 = (q.2-a q.1) * secant (f q.1) (a q.1) 0 q.2 := by
      rw [secant_mul (hf.sm _), hr, sub_zero]
    have hg' : g q.1 q.2 = (q.2-a q.1) * secant (g q.1) (a q.1) 0 q.2 := by
      rw [secant_mul (hg.sm _), (hz _ _).mp (hr _), sub_zero]
    rw [ratio, if_neg (show f q.1 q.2 ≠ 0 by rw [hf']; exact mul_ne_zero hn' hq), hf',hg',
      mul_div_mul_left _ _ hn']
  · refine hg.quotient_jet hf p hp (r:=fun s => ratio (g s) (f s)) ?_ n
    have hc : Continuous (fun q : S × ℝ => f q.1 q.2) := hf.ct 0
    filter_upwards [hc.continuousAt.eventually_ne hp] with q hq
    exact if_neg hq

theorem RootLabel.coincide {F : Space D} {u : ℤ → ℝ} (h : RootLabel D m F u)
    (hm : 0 < m) (x : ℝ) : F.fn x = 0 ↔ signedProduct m u x = 0 :=
  (h.root x).trans (signed_root hm h.inc h.step x).symm

theorem RootLabel.positive {F : Space D} {u : ℤ → ℝ} (h : RootLabel D m F u)
    (hd : D < 0) (hm : 0 < m) : ∀ x, 0 < ratio (signedProduct m u) F.fn x := by
  have hg := signed_hyper hd hm h.inc h.step
  have hs := smooth_ratio F.hyp hg (h.coincide hm)
  rcases sign_dichotomy hs.continuous (ratio_nonzero F.hyp hg (h.coincide hm)) with hp|hp
  · exact hp
  · have h0 := hp (u 0)
    rw [ratio, if_pos ((h.root _).mpr ⟨0,rfl⟩)] at h0
    exact ((div_pos (signed_up hm h.inc h.step) ((h.dir _).mpr ⟨0,by norm_num⟩)).not_ge h0.le).elim

theorem ratio_signed_jets (hd : D < 0) (hm : 0 < m)
    {w : S → Space D} {u : S → ℤ → ℝ} (hw : Continuous w)
    (hu : Continuous u) (h : ∀ s, RootLabel D m (w s) (u s)) :
    Jets (fun s => ratio (signedProduct m (u s)) (w s).fn) := by
  have hf : Jets (fun s => (w s).fn) := ⟨(family_space hw).sm, (family_space hw).cont_jet'⟩
  refine ratio_jets hf (signed_jets m hu) (fun s => (w s).hyp)
    (fun s => signed_hyper hd hm (h s).inc (h s).step) (fun s => (h s).coincide hm) ?_
  intro s x hx
  obtain ⟨i,hi⟩ := ((h s).root x).mp hx
  exact ⟨fun t => u t i, (continuous_apply i).comp hu, hi,
    fun t => ((h t).root _).mpr ⟨i,rfl⟩⟩

#print axioms ratio_signed_jets
end ArnoldHyper
