import HyperbolicRoots
import Hessian
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper

/-! The Cartesian statement of Arnold 2002-3. Points of the plane are represented
by complex numbers, all derivatives here are real derivatives. The C∞ topology
is induced by taking all angular derivatives on the unit circle. -/

variable {D : ℝ} {F : ℝ → ℝ}

@[ext] structure Plane (D : ℝ) (hD : 1 < D) where
  fn : ℂ → ℝ
  hyp : CartesianHyper D fn

variable {hD : 1 < D}

def restrictCircle (f : Plane D hD) : Space D := ⟨angular f.fn, f.hyp.to_angular hD⟩
def extendCircle (hD : 1 < D) (f : Space D) : Plane D hD :=
  ⟨cartesian D f.fn, f.hyp.to_cartesian hD⟩

instance : TopologicalSpace (Plane D hD) :=
  TopologicalSpace.induced restrictCircle inferInstance

theorem restrict_extend (hD : 1 < D) (f : Space D) :
    restrictCircle (extendCircle hD f) = f := Space.ext (angular_cartesian D f.hyp.per)

theorem extend_restrict (f : Plane D hD) : extendCircle hD (restrictCircle f) = f :=
  Plane.ext (cartesian_angular hD f.hyp.origin f.hyp.homogeneous)

def planeEquiv (hD : 1 < D) : Plane D hD ≃ₜ Space D where
  toFun := restrictCircle
  invFun := extendCircle hD
  left_inv := extend_restrict
  right_inv := restrict_extend hD
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    rw [show restrictCircle ∘ extendCircle hD = id from funext (restrict_extend hD)]
    exact continuous_id

/-- A continuous family of null lines of the actual Cartesian Hessian, in the
fixed frame. The index is the displacement per circuit measured in full turns. -/
def CartesianIndex (g : ℂ → ℝ) (i : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ x : ℝ, fderiv ℝ (fderiv ℝ g) (Complex.exp (↑x * Complex.I))
      (Complex.exp (↑(θ x) * Complex.I)) (Complex.exp (↑(θ x) * Complex.I)) = 0) ∧
    ∀ x, θ (x + 2*π) = θ x + i*(2*π)

theorem plane_index (f : Plane D hD) (i : ℝ) :
    CartesianIndex f.fn i ↔ IsIndex D (restrictCircle f).fn i := by
  let F := restrictCircle f
  have he : f.fn = cartesian D F.fn :=
    (cartesian_angular hD f.hyp.origin f.hyp.homogeneous).symm
  have hz (x θ : ℝ) : fderiv ℝ (fderiv ℝ f.fn) (Complex.exp (↑x * Complex.I))
      (Complex.exp (↑θ * Complex.I)) (Complex.exp (↑θ * Complex.I)) =
      nullQ D (restrictCircle f).fn x θ := by
    rw [he]
    exact directional_Hessian F.hyp.sm F.hyp.per x θ
  simp only [CartesianIndex, IsIndex, hz]

theorem component_restrict (f g : Plane D hD) :
    g ∈ connectedComponent f ↔ restrictCircle g ∈ connectedComponent (restrictCircle f) := by
  constructor
  · exact fun h => (planeEquiv hD).continuous.mapsTo_connectedComponent f h
  · intro hg
    have hc := (planeEquiv hD).symm.continuous.mapsTo_connectedComponent (restrictCircle f) hg
    change extendCircle hD (restrictCircle g) ∈ connectedComponent (extendCircle hD (restrictCircle f)) at hc
    rwa [extend_restrict,extend_restrict] at hc

/-- The rotation index is a complete invariant. -/
theorem arnold_2002_3 (D : ℝ) (hD : 1 < D) (f g : Plane D hD) :
    g ∈ connectedComponent f ↔ ∃ i, CartesianIndex f.fn i ∧ CartesianIndex g.fn i := by
  simp only [component_restrict, components_iff_index hD, plane_index]

/-- Every pair with equal index can even be joined by a family jointly smooth
in time and point on the punctured plane. -/
theorem smooth_join_cartesian (f g : Plane D hD) (i : ℝ)
    (hf : CartesianIndex f.fn i) (hg : CartesianIndex g.fn i) :
    ∃ H : ℝ → ℂ → ℝ, H 0 = f.fn ∧ H 1 = g.fn ∧
      (∀ t, CartesianHyper D (H t)) ∧
      ∀ t z, z ≠ 0 → ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => H w.1 w.2) (t,z) := by
  have h := (arnold_2002_3 D hD f g).mpr ⟨i,hf,hg⟩
  have ha := (component_restrict f g).mp h
  have hturn := (mem_iff_turn hD _ _).mp ha
  obtain ⟨H,hs,h0,h1,hh⟩ := join_of_turn hD (restrictCircle f).hyp (restrictCircle g).hyp hturn
  refine ⟨fun t => cartesian D (H t), ?_, ?_, fun t => (hh t).to_cartesian hD, ?_⟩
  · dsimp only
    rw [h0]
    exact cartesian_angular hD f.hyp.origin f.hyp.homogeneous
  · dsimp only
    rw [h1]
    exact cartesian_angular hD g.hyp.origin g.hyp.homogeneous
  · exact fun t _ hz => cartesian_family D hs (fun t => (hh t).per) t hz

def Label (f : Plane D hD) (m : ℤ) : Prop :=
  2 ≤ m ∧ (∀ i, CartesianIndex f.fn i ↔ i = 1 - (m:ℝ)/2) ∧
    ∀ s, (roots (angular f.fn) s).Finite ∧ (roots (angular f.fn) s).ncard = (2*m).toNat

theorem label_of_turn (f : Plane D hD) {m : ℤ} (hm : 2 ≤ m)
    (ht : turn D (restrictCircle f).fn = m*(2*π)) : Label f m := by
  refine ⟨hm,?_,?_⟩
  · intro i
    rw [plane_index, index_iff (restrictCircle f).hyp, crossIndex, ht]
    have he : ((m:ℝ)*(2*π))/(4*π) = m/2 := by field_simp; norm_num
    rw [he]
  · intro s
    have hc : (roots (angular f.fn) s).ncard = (2*m).toNat :=
      count_roots_positive (restrictCircle f).hyp (by linarith) ht s
    exact ⟨Set.finite_of_ncard_pos (by rw [hc]; omega),hc⟩

theorem classified (f : Plane D hD) : ∃! m, Label f m := by
  obtain ⟨m,hm,ht⟩ := turn_ge_two (restrictCircle f).hyp hD
  have h := label_of_turn f hm ht
  refine ⟨m,h,?_⟩
  intro n hn
  have ha := (h.2.2 0).2
  have hb := (hn.2.2 0).2
  have hc := hn.1
  omega

theorem realize_label (D : ℝ) (hD : 1 < D) (m : ℤ) (hm : 2 ≤ m) :
    ∃ f : Plane D hD, Label f m := by
  obtain ⟨f,h⟩ := all_windings D hD m hm
  exact ⟨extendCircle hD f, label_of_turn _ hm (by rw [restrict_extend,h])⟩

theorem component_iff_root_count (f g : Plane D hD) (s : ℝ) :
    g ∈ connectedComponent f ↔
      (roots (angular f.fn) s).ncard = (roots (angular g.fn) s).ncard := by
  obtain ⟨m,hm,_⟩ := classified f
  obtain ⟨n,hn,_⟩ := classified g
  rw [arnold_2002_3, (hm.2.2 s).2,(hn.2.2 s).2]
  simp only [hm.2.1, hn.2.1]
  constructor
  · rintro ⟨i,hi,hj⟩
    have he : (m:ℝ) = n := by linarith
    have : m = n := by exact_mod_cast he
    rw [this]
  · intro he
    have h1 := hm.1
    have h2 := hn.1
    have : m = n := by omega
    exact ⟨_,rfl,by rw [this]⟩

#print axioms arnold_2002_3
#print axioms smooth_join_cartesian
#print axioms classified
#print axioms realize_label
#print axioms component_iff_root_count
end ArnoldHyper



