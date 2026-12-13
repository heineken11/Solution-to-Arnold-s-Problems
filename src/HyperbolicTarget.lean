import HyperbolicCircle
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {F G : ℝ → ℝ}

def shift (u : ℝ → ℝ) (s x : ℝ) := u x - u s

theorem Data.shift_valid {D p : ℝ} {u l : ℝ → ℝ} (h : Data D p u l) (s : ℝ) :
    Data D p (shift u s) l := by
  have hd (x : ℝ) : deriv (shift u s) x = deriv u x := ((diff h.smu x).sub_const _).deriv
  refine ⟨h.smu.sub contDiff_const, h.sml, ?_, h.per, ?_, ?_, ?_⟩
  · intro x; simp only [shift,h.step]; ring
  · exact fun x => hd x ▸ h.pos x
  · exact fun x => hd x ▸ h.small x
  · intro x; rw [hd]; exact h.eqn x

theorem target_circle {D p r : ℝ} {u l : ℝ → ℝ} (hD : 1 < D)
    (hp : ∃ m : ℤ, p = m*(2*Real.pi)) (h : Data D p u l)
    (hu : ∀ s, u (s+2*π) = u s + r) (hl : Periodic l (2*π)) :
    ∃ g : ℝ → Space D, Nonempty (Circle ≃ₜ Set.range g) ∧
      ∀ s, (g s).fn = rebuild D (shift u s) l := by
  let g (s : ℝ) : Space D := ⟨_,(h.shift_valid s).rebuild_hyper hD hp⟩
  have hv (s x : ℝ) : invFun (shift u s) x = invFun u (x+u s) := by
    apply (h.shift_valid s).bij.1
    rw [invFun_eq ((h.shift_valid s).bij.2 x)]
    unfold shift
    rw [invFun_eq (h.bij.2 _), add_sub_cancel_right]
  have hg (s x : ℝ) : (g s).fn x = rebuild D u l (x+u s) := by
    change rebuild D (shift u s) l x = _
    rw [rebuild, hv, rebuild]
  have hc : Continuous g := by
    apply smooth_family_cont
    simp only [hg]
    exact (h.rebuild_hyper hD hp).sm.comp (contDiff_snd.add (h.smu.comp contDiff_fst))
  have hs (x : ℝ) : invFun u (x+r) = invFun u x + 2*π := by
    apply h.bij.1
    rw [invFun_eq (h.bij.2 _),hu,invFun_eq (h.bij.2 _)]
  have he : Periodic g (2*π) := by
    intro s
    apply Space.ext
    ext x
    rw [hg,hg,hu,← add_assoc, rebuild,rebuild,hs,hl _,Real.sin_add_two_pi]
  have hinv (s : ℝ) : invFun (shift u s) 0 = s := by
    rw [hv, zero_add]
    exact leftInverse_invFun h.bij.1 _
  refine ⟨g, circle_of_periodic g hc he ?_, fun _ => rfl⟩
  intro a b hab
  have ha : Phase D (g a).fn p (invFun (shift u a)) (l ∘ invFun (shift u a)) :=
    (h.shift_valid a).phase hD
  have hb : Phase D (g b).fn p (invFun (shift u b)) (l ∘ invFun (shift u b)) :=
    (h.shift_valid b).phase hD
  rw [hab] at ha
  obtain ⟨⟨k,hk⟩,_⟩ := ha.unique hb
  specialize hk 0
  rw [hinv,hinv] at hk
  exact ⟨k,hk⟩

#print axioms target_circle
end ArnoldHyper

