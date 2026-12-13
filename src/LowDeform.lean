import LowRatio
import LowStraight
import LowLocal
import LowShift
import LowFirst

/-! # Continuous deformation through signed products and straightened configurations -/
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {S : Type} [TopologicalSpace S] {D : ℝ} {m : ℕ}

theorem continuous_by_labels (hd : D < 0) (hm : 0 < m)
    {w z : S → Space D} (hw : Continuous w)
    (ht : ∀ s, turn D (w s).fn = -((m:ℝ)*(2*π)))
    (A : S → (ℤ → ℝ) → ℝ → ℝ)
    (hz : ∀ s u, RootLabel D m (w s) u → (z s).fn = A s u)
    (H : ∀ (T : Set S) (u : T → ℤ → ℝ), Continuous u →
      (∀ s : T, RootLabel D m (w s.val) (u s)) → Jets (fun s : T => A s.val (u s))) :
    Continuous z := by
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨U,hU,hws,v,hv,hc⟩ := local_labels hd hm (w s) (ht s)
  let T := w ⁻¹' U
  let u := fun t : T => v (w t.val)
  have hc' : Continuous u := by
    apply continuous_pi
    intro i
    exact continuousOn_iff_continuous_restrict.mp
      ((hc i).comp hw.continuousOn (mapsTo_preimage w U))
  have hu (t : T) : RootLabel D m (w t.val) (u t) := hv _ t.property
  have hh : Jets (fun t : T => (z t.val).fn) := by
    rw [show (fun t : T => (z t.val).fn) = (fun t : T => A t.val (u t)) from
      funext fun t => hz _ _ (hu t)]
    exact H T u hc' hu
  have hct : ContinuousOn z T :=
    continuousOn_iff_continuous_restrict.mpr (Jets.intoSpace (a:=fun t : T => z t.val) hh)
  exact (hct s hws).continuousAt ((hU.preimage hw).mem_nhds hws)

theorem continuous_deformations (hd : D < 0) (hm : 0 < m)
    {w : S → Space D} {a : S → ℝ} (hw : Continuous w)
    (ht : ∀ s, turn D (w s).fn = -((m:ℝ)*(2*π))) (ha : Continuous a)
    (ha' : ∀ s, a s ∈ Icc (0:ℝ) 1) :
    ∃ H K : S → Space D, Continuous H ∧ Continuous K ∧
      ∀ s u, RootLabel D m (w s) u →
        (H s).fn = fixedBlend D (a s) (w s).fn (signedProduct m u) ∧
        (K s).fn = signedProduct m (straight m u (a s)) := by
  have hex (s : S) : ∃ u, RootLabel D m (w s) u := by
    obtain ⟨U,_,hs,u,h,_⟩ := local_labels hd hm (w s) (ht s)
    exact ⟨u (w s),h _ hs⟩
  choose v hv using hex
  let H : S → Space D := fun s =>
    ⟨fixedBlend D (a s) (w s).fn (signedProduct m (v s)),
      fixedBlend_hyper hd.ne (w s).hyp (signed_hyper hd hm (hv s).inc (hv s).step)
        ((hv s).coincide hm) ((hv s).positive hd hm) (ha' s)⟩
  let K : S → Space D := fun s =>
    ⟨signedProduct m (straight m (v s) (a s)),
      signed_hyper hd hm (straight_strict hm (hv s).inc (ha' s))
        (straight_period hm (hv s).step (a s))⟩
  have he (s : S) (u : ℤ → ℝ) (h : RootLabel D m (w s) u) :
      (H s).fn = fixedBlend D (a s) (w s).fn (signedProduct m u) ∧
      (K s).fn = signedProduct m (straight m u (a s)) := by
    obtain ⟨i,hi,hu⟩ := (hv s).shift h
    rw [show u = fun j => v s (j+i) from funext hu,
      signed_shift hm (hv s).step i hi,
      show straight m (fun j => v s (j+i)) (a s) =
        fun j => straight m (v s) (a s) (j+i) from
        funext (straight_shift hm (hv s).step _ _),
      signed_shift hm (straight_period hm (hv s).step (a s)) i hi]
    exact ⟨rfl,rfl⟩
  refine ⟨H,K,?_,?_,he⟩
  · apply continuous_by_labels hd hm hw ht
      (fun s u => fixedBlend D (a s) (w s).fn (signedProduct m u))
      (fun s u h => (he s u h).1)
    intro T u hu h
    have hc : Continuous (fun t : T => w t.val) := hw.comp continuous_subtype_val
    have hf : Jets (fun t : T => (w t.val).fn) :=
      ⟨(family_space hc).sm, (family_space hc).cont_jet'⟩
    exact fixedBlend_jets D (g:=fun t => signedProduct m (u t)) hf
      (ratio_signed_jets hd hm hc hu h) (fun s => (h s).positive hd hm)
      (ha.comp continuous_subtype_val) (fun s => ha' s.val)
  · apply continuous_by_labels hd hm hw ht
      (fun s u => signedProduct m (straight m u (a s)))
      (fun s u h => (he s u h).2)
    intro T u hu _
    exact signed_jets m (u:=fun t : T => straight m (u t) (a t.val))
      ((straight_cont m).comp (hu.prodMk (ha.comp continuous_subtype_val)))

#print axioms continuous_deformations
end ArnoldHyper
