import TubeBase
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

/-!
## A compact domain with connected, regular, nonquadric boundary

All coordinates are real Cartesian coordinates. The product norm used for the
topology by Lean is not used to define the Euclidean spheres below.
-/

/-- A globally smooth defining function obtained by removing the square root. -/
def tubeQuartic (e : ℝ) (w : D5) : ℝ :=
  (sq3 w.1 + sq2 w.2 + 1 - e^2)^2 - 4*sq3 w.1

theorem tubeQuartic_smooth (e : ℝ) : ContDiff ℝ ∞ (tubeQuartic e) := by
  unfold tubeQuartic sq3 sq2
  fun_prop

private lemma quartic_factor (e : ℝ) (w : D5) :
    tubeQuartic e w =
      (tubeFn w.1 w.2 - e^2) *
      (sq3 w.1 + sq2 w.2 + (1 - e^2) + 2 * Real.sqrt (sq3 w.1)) := by
  unfold tubeQuartic tubeFn
  have hr := Real.sq_sqrt (s3_pos w.1)
  generalize sq3 w.1 = x at *
  generalize Real.sqrt x = r at *
  rw [← hr]
  ring

private lemma quartic_factor_pos {e : ℝ} (he : 0 < e) (he1 : e < 1) (w : D5) :
    0 < sq3 w.1 + sq2 w.2 + (1 - e^2) + 2 * Real.sqrt (sq3 w.1) := by
  have h : 0 < 1 - e^2 := by nlinarith
  have hx := s3_pos w.1
  have hy := s2_pos w.2
  positivity

theorem tube_quartic_sublevel {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    tube e = {w | tubeQuartic e w ≤ 0} := by
  ext w
  change tubeFn w.1 w.2 ≤ e^2 ↔ tubeQuartic e w ≤ 0
  rw [quartic_factor, ← sub_nonpos (a := tubeFn w.1 w.2)]
  have hp := quartic_factor_pos he he1 w
  constructor
  · exact fun h => mul_nonpos_of_nonpos_of_nonneg h hp.le
  · exact fun h => le_of_not_gt (fun hn => (mul_pos hn hp).not_ge h)

private lemma quartic_eq_iff {e : ℝ} (he : 0 < e) (he1 : e < 1) (w : D5) :
    tubeQuartic e w = 0 ↔ tubeFn w.1 w.2 = e^2 := by
  rw [quartic_factor, mul_eq_zero, or_iff_left (quartic_factor_pos he he1 w).ne', sub_eq_zero]

private lemma radius_pos {e : ℝ} (he : 0 < e) (he1 : e < 1) {w : D5}
    (hw : tubeFn w.1 w.2 ≤ e^2) : 0 < Real.sqrt (sq3 w.1) := by
  unfold tubeFn at hw
  have h := bound2 (Real.sqrt (sq3 w.1)-1) e he.le (by linarith [s2_pos w.2])
  linarith [(abs_le.mp h).1]

private lemma sq3_scale (s : ℝ) (x : D3) : sq3 (s • x) = s^2 * sq3 x := by
  simp [sq3]
  ring

private lemma sq2_scale (s : ℝ) (x : D2) : sq2 (s • x) = s^2 * sq2 x := by
  simp [sq2]
  ring

/-- Differentiating the level function along a line through the core sphere. -/
private lemma scalar_deriv {e r : ℝ} :
    HasDerivAt (fun t : ℝ =>
      (e^2 * (t^2 - 1)) * (4*(1+t*(r-1)) + e^2*(t^2-1))) (8*e^2*r) 1 := by
  have hi := hasDerivAt_id' (1 : ℝ)
  have hu := ((hi.fun_pow 2).sub_const 1).const_mul (e^2)
  have hv := ((hi.mul_const (r-1)).const_add 1).const_mul 4
  convert hu.mul (hv.add hu) using 1
  norm_num
  ring

private lemma quartic_line {w : D5} {e r : ℝ} (hr : 0 < r)
    (hx : sq3 w.1 = r^2) (hy : (r-1)^2 + sq2 w.2 = e^2) (t : ℝ) :
    tubeQuartic e (((1+t*(r-1))/r) • w.1, t • w.2) =
     (e^2 * (t^2-1)) * (4*(1+t*(r-1)) + e^2*(t^2-1)) := by
  simp only [tubeQuartic, sq3_scale, sq2_scale, hx]
  have hx' : ((1+t*(r-1))/r)^2*r^2 = (1+t*(r-1))^2 := by field_simp
  rw [hx', ← hy]
  ring

theorem quartic_regular {e : ℝ} (he : 0 < e) (he1 : e < 1) {w : D5}
    (hw : tubeQuartic e w = 0) : Function.Surjective (fderiv ℝ (tubeQuartic e) w) := by
  have hy := (quartic_eq_iff he he1 w).mp hw
  let r := Real.sqrt (sq3 w.1)
  have hr : 0 < r := radius_pos he he1 hy.le
  let γ : ℝ → D5 := fun t => (((1+t*(r-1))/r) • w.1, t • w.2)
  have hγ : w = γ 1 := by simp [γ, div_self hr.ne']
  have hd : DifferentiableAt ℝ γ 1 := by unfold γ; fun_prop
  have hf := ((tubeQuartic_smooth e).differentiable (by simp) w).hasFDerivAt
  have hc := hf.comp_hasDerivAt_of_eq 1 hd.hasDerivAt hγ
  have hid : tubeQuartic e ∘ γ =
      fun t : ℝ => (e^2 * (t^2-1)) * (4*(1+t*(r-1)) + e^2*(t^2-1)) := by
    funext t
    exact quartic_line hr (Real.sq_sqrt (s3_pos w.1)).symm hy t
  rw [hid] at hc
  have hval := hc.unique scalar_deriv
  intro c
  refine ⟨(c / (8*e^2*r)) • deriv γ 1, ?_⟩
  rw [map_smul, hval, smul_eq_mul, div_mul_cancel₀ _ (by positivity)]

theorem tube_boundary {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    frontier (tube e) = {w | tubeQuartic e w = 0} := by
  rw [tube_quartic_sublevel he he1]
  refine Subset.antisymm
    (frontier_le_subset_eq (tubeQuartic_smooth e).continuous continuous_const) ?_
  intro w hw
  change tubeQuartic e w = 0 at hw
  refine ⟨subset_closure (show tubeQuartic e w ≤ 0 from hw.le), ?_⟩
  intro hi
  have hm : IsMaxOn (tubeQuartic e) {x | tubeQuartic e x ≤ 0} w :=
    fun x hx => le_trans hx hw.ge
  have hzero := (hm.isLocalMax (mem_interior_iff_mem_nhds.mp hi)).fderiv_eq_zero
  obtain ⟨v,hv⟩ := quartic_regular he he1 hw 1
  simp [hzero] at hv

theorem mem_tube_boundary {e : ℝ} (he : 0 < e) (he1 : e < 1) (w : D5) :
    w ∈ frontier (tube e) ↔ tubeFn w.1 w.2 = e^2 := by
  rw [tube_boundary he he1, Set.mem_setOf, quartic_eq_iff he he1]

private def axis : D5 := ((1,0,0),0,0)

theorem tube_interior_nonempty {e : ℝ} (he : 0 < e) : (interior (tube e)).Nonempty := by
  let U := {w : D5 | tubeFn w.1 w.2 < e^2}
  have ho : IsOpen U := by
    unfold U tubeFn sq3 sq2
    exact isOpen_lt (by fun_prop) continuous_const
  have hsub : U ⊆ tube e := by
    intro w hw
    exact (show tubeFn w.1 w.2 < e^2 from hw).le
  refine ⟨axis, interior_maximal hsub ho ?_⟩
  simp [U, axis, tubeFn, sq2, sq3]
  positivity

private theorem tube_axis {e : ℝ} (he : 0 < e) (he1 : e < 1) (t : ℝ) :
    t • axis ∈ frontier (tube e) ↔ (|t|-1)^2=e^2 := by
  rw [mem_tube_boundary he he1]
  simp [tubeFn, sq3, sq2, axis, Real.sqrt_sq_eq_abs]

/-- Every affine quadratic equation vanishing at the four axial intersections
also vanishes at the origin, which is not on the surface. -/
theorem tube_not_quadric {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ¬ ∃ (Q : QuadraticForm ℝ D5) (L : D5 →ₗ[ℝ] ℝ) (c : ℝ),
      frontier (tube e) = {w | Q w + L w + c = 0} := by
  rintro ⟨Q,L,c,heq⟩
  have h (t : ℝ) (ht : (|t|-1)^2=e^2) :
      t*t*Q axis + t*L axis + c = 0 := by
    have hm := (tube_axis he he1 t).mpr ht
    rw [heq, mem_setOf, QuadraticMap.map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hm
    exact hm
  have h₁ := h (1+e) (by rw [abs_of_pos (by linarith)]; ring)
  have h₂ := h (-(1+e)) (by rw [abs_neg, abs_of_pos (by linarith)]; ring)
  have h₃ := h (1-e) (by rw [abs_of_pos (by linarith)]; ring)
  have h₄ := h (-(1-e)) (by rw [abs_neg, abs_of_pos (by linarith)]; ring)
  have hq : Q axis = 0 := by
    apply (mul_eq_zero.mp (show (8*e)*Q axis = 0 by linear_combination h₁+h₂-h₃-h₄)).resolve_left
    positivity
  rw [hq] at h₁ h₂
  have hc : c = 0 := by linear_combination h₁/2+h₂/2
  have hz : (0:ℝ) • axis ∈ frontier (tube e) := by
    rw [heq, mem_setOf]
    simp [hc]
  rw [tube_axis he he1, abs_zero] at hz
  nlinarith

/-- Euclidean 2-sphere and solid 3-ball in the Cartesian coordinates of the integral. -/
def roundSphere (r : ℝ) : Set D3 := {z | sq3 z = r^2}
def roundBall (r : ℝ) : Set D3 := {z | sq3 z ≤ r^2}

private lemma sphere_subset_ball (r : ℝ) : roundSphere r ⊆ roundBall r :=
  fun _ hz => le_of_eq (show sq3 _ = r^2 from hz)

private lemma sphere_compact {r : ℝ} (hr : 0 < r) : IsCompact (roundSphere r) := by
  apply compact_of_box r
  · unfold roundSphere sq3
    exact isClosed_eq (by fun_prop) continuous_const
  · exact fun z hz => sq3_le_norm z r hr.le (sphere_subset_ball r hz)

private lemma ball_compact {r : ℝ} (hr : 0 < r) : IsCompact (roundBall r) := by
  apply compact_of_box r
  · unfold roundBall sq3
    exact isClosed_le (by fun_prop) continuous_const
  · exact fun z hz => sq3_le_norm z r hr.le hz

private lemma ball_path (r : ℝ) : IsPathConnected (roundBall r) := by
  have h : StarConvex ℝ (0:D3) (roundBall r) := by
    refine starConvex_zero_iff.mpr ?_
    intro z hz a ha hb
    change sq3 (a • z) ≤ r^2
    rw [sq3_scale]
    have h₁ : a^2 ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_left (s3_pos z) h₁).trans hz
  apply h.isPathConnected
  simpa [roundBall, sq3] using sq_nonneg r

private lemma sphere_path {r : ℝ} (hr : 0 < r) : IsPathConnected (roundSphere r) := by
  have hdim : 1 < Module.rank ℝ D3 := by
    apply Module.one_lt_rank_of_one_lt_finrank
    norm_num [D3, D2, Module.finrank_prod]
  let f : D3 → D3 := fun x => (r / Real.sqrt (sq3 x)) • x
  have hpos : ∀ x ∈ ({(0:D3)} : Set D3)ᶜ, Real.sqrt (sq3 x) ≠ 0 := by
    intro x hx hzero
    have hs : sq3 x = 0 := by simpa [hzero] using (Real.sq_sqrt (s3_pos x)).symm
    have hn := sq3_le_norm x 0 le_rfl (by simp [hs])
    exact hx (norm_le_zero_iff.mp hn)
  have hc : ContinuousOn f {(0:D3)}ᶜ := by
    have hx : Continuous (fun x : D3 => Real.sqrt (sq3 x)) := by unfold sq3; fun_prop
    exact (continuousOn_const.div hx.continuousOn hpos).smul continuousOn_id
  have him : f '' {(0:D3)}ᶜ = roundSphere r := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      change sq3 ((r / Real.sqrt (sq3 x)) • x) = r^2
      rw [sq3_scale, div_pow]
      have hne := pow_ne_zero 2 (hpos x hx)
      have hs := Real.sq_sqrt (s3_pos x)
      rw [hs] at hne ⊢
      exact div_mul_cancel₀ _ hne
    · intro x hx
      change sq3 x = r^2 at hx
      refine ⟨x, ?_, ?_⟩
      · intro hh
        obtain rfl : x = 0 := hh
        have h₀ : sq3 (0:D3) = 0 := by simp [sq3]
        nlinarith
      · simp [f, hx, Real.sqrt_sq hr.le, div_self hr.ne']
  rw [← him]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hdim 0).image' hc

private def tubeOffset (w : D5) : D3 := (Real.sqrt (sq3 w.1) - 1, w.2)
private def tubeRadial (w : D5) : D3 := (Real.sqrt (sq3 w.1))⁻¹ • w.1
private def tubePoint (x z : D3) : D5 := ((1 + z.1) • x, z.2)

private lemma sq3_tubeOffset (w : D5) : sq3 (tubeOffset w) = tubeFn w.1 w.2 := by
  simp only [tubeOffset, sq3, tubeFn, sq2, add_assoc]

private lemma core_radius {e : ℝ} (he : 0 < e) (he1 : e < 1)
    {x z : D3} (hx : x ∈ roundSphere 1) (hz : z ∈ roundBall e) :
    Real.sqrt (sq3 (tubePoint x z).1) = 1 + z.1 ∧ 0 < 1 + z.1 := by
  have h : |z.1| ≤ e := by
    apply bound2 _ _ he.le
    change z.1^2 + z.2.1^2 + z.2.2^2 ≤ e^2 at hz
    linarith [sq_nonneg z.2.1, sq_nonneg z.2.2]
  have hpos : 0 < 1+z.1 := by linarith [(abs_le.mp h).1]
  change sq3 x = 1^2 at hx
  refine ⟨?_,hpos⟩
  simp [tubePoint, sq3_scale, hx, Real.sqrt_sq hpos.le]

private lemma offset_point {e : ℝ} (he : 0 < e) (he1 : e < 1)
    {x z : D3} (hx : x ∈ roundSphere 1) (hz : z ∈ roundBall e) :
    tubeOffset (tubePoint x z) = z := by
  unfold tubeOffset
  rw [(core_radius he he1 hx hz).1]
  simp [tubePoint]

private lemma radial_point {e : ℝ} (he : 0 < e) (he1 : e < 1)
    {x z : D3} (hx : x ∈ roundSphere 1) (hz : z ∈ roundBall e) :
    tubeRadial (tubePoint x z) = x := by
  obtain ⟨h,hpos⟩ := core_radius he he1 hx hz
  unfold tubeRadial
  rw [h]
  exact inv_smul_smul₀ hpos.ne' x

private lemma point_radial_offset {w : D5} (h : 0 < Real.sqrt (sq3 w.1)) :
    tubePoint (tubeRadial w) (tubeOffset w) = w := by
  simp [tubePoint, tubeOffset, tubeRadial, smul_inv_smul₀ h.ne']

private lemma radial_mem {w : D5} (h : 0 < Real.sqrt (sq3 w.1)) :
    tubeRadial w ∈ roundSphere 1 := by
  change sq3 (tubeRadial w) = 1^2
  have hsq := pow_ne_zero 2 h.ne'
  rw [tubeRadial, sq3_scale, inv_pow, Real.sq_sqrt (s3_pos w.1)] 
  rw [Real.sq_sqrt (s3_pos w.1)] at hsq
  exact (inv_mul_cancel₀ hsq).trans (one_pow 2).symm

/-- The same parametrization works for the solid tube and for its boundary.
We restrict the offset to a compact subset of the closed three-ball. -/
private def tubeHomeoOn {e : ℝ} (he : 0 < e) (he1 : e < 1)
    {K : Set D3} {T : Set D5} (hc : IsCompact K) (hk : K ⊆ roundBall e)
    (ht : ∀ w, w ∈ T ↔ tubeOffset w ∈ K) :
    (↥(roundSphere 1) × ↥K) ≃ₜ ↥T := by
  have hp (w : ↥T) : 0 < Real.sqrt (sq3 w.val.1) := by
    apply radius_pos he he1
    rw [← sq3_tubeOffset]
    exact hk ((ht _).mp w.property)
  let F : (↥(roundSphere 1) × ↥K) ≃ ↥T := {
    toFun := fun x => ⟨tubePoint x.1 x.2, (ht _).mpr (by
      rw [offset_point he he1 x.1.property (hk x.2.property)]
      exact x.2.property)⟩
    invFun := fun w => (⟨tubeRadial w, radial_mem (hp w)⟩, ⟨tubeOffset w, (ht _).mp w.property⟩)
    left_inv := fun x => Prod.ext
      (Subtype.ext (radial_point he he1 x.1.property (hk x.2.property)))
      (Subtype.ext (offset_point he he1 x.1.property (hk x.2.property)))
    right_inv := fun w => Subtype.ext (point_radial_offset (hp w))
  }
  haveI : CompactSpace ↥(roundSphere 1) :=
    isCompact_iff_compactSpace.mp (sphere_compact one_pos)
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hc
  refine Continuous.homeoOfEquivCompactToT2 (f := F) ?_
  apply Continuous.subtype_mk
  change Continuous (fun x : ↥(roundSphere 1) × ↥K => tubePoint x.1 x.2)
  unfold tubePoint
  fun_prop

/-- The body is homeomorphic to a two-sphere times a solid three-ball. -/
def tubeHomeo {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    (↥(roundSphere 1) × ↥(roundBall e)) ≃ₜ ↥(tube e) :=
  tubeHomeoOn he he1 (ball_compact he) (Subset.refl _) (by
    intro w
    change tubeFn w.1 w.2 ≤ e^2 ↔ sq3 (tubeOffset w) ≤ e^2
    rw [sq3_tubeOffset])

/-- Its boundary is homeomorphic to the product of two two-spheres. -/
def tubeBoundaryHomeo {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    (↥(roundSphere 1) × ↥(roundSphere e)) ≃ₜ ↥(frontier (tube e)) :=
  tubeHomeoOn he he1 (sphere_compact he) (sphere_subset_ball e) (by
    intro w
    rw [mem_tube_boundary he he1]
    change tubeFn w.1 w.2 = e^2 ↔ sq3 (tubeOffset w) = e^2
    rw [sq3_tubeOffset])

local instance pathProd {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [PathConnectedSpace U] [PathConnectedSpace V] : PathConnectedSpace (U × V) where
  nonempty := by
    obtain ⟨u⟩ := PathConnectedSpace.nonempty (X := U)
    obtain ⟨v⟩ := PathConnectedSpace.nonempty (X := V)
    exact ⟨(u,v)⟩
  joined x y := ⟨(PathConnectedSpace.somePath x.1 y.1).prod
    (PathConnectedSpace.somePath x.2 y.2)⟩

theorem tube_path {e : ℝ} (he : 0 < e) (he1 : e < 1) : IsPathConnected (tube e) := by
  haveI := isPathConnected_iff_pathConnectedSpace.mp (sphere_path (r := 1) one_pos)
  haveI := isPathConnected_iff_pathConnectedSpace.mp (ball_path e)
  let H := tubeHomeo he he1
  exact isPathConnected_iff_pathConnectedSpace.mpr (H.surjective.pathConnectedSpace H.continuous)

theorem tube_boundary_path {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    IsPathConnected (frontier (tube e)) := by
  haveI := isPathConnected_iff_pathConnectedSpace.mp (sphere_path (r := 1) one_pos)
  haveI := isPathConnected_iff_pathConnectedSpace.mp (sphere_path he)
  let H := tubeBoundaryHomeo he he1
  exact isPathConnected_iff_pathConnectedSpace.mpr (H.surjective.pathConnectedSpace H.continuous)

/-- The properties of the actual Cartesian domain used by the volume integral.
The regular level-set description gives smoothness of the entire boundary. -/
structure TubeGeometry (e : ℝ) : Prop where
  compact : IsCompact (tube e)
  interior_nonempty : (interior (tube e)).Nonempty
  smooth : ContDiff ℝ ∞ (tubeQuartic e)
  sublevel : tube e = {w | tubeQuartic e w ≤ 0}
  boundary : frontier (tube e) = {w | tubeQuartic e w = 0}
  regular : ∀ w ∈ frontier (tube e), Function.Surjective (fderiv ℝ (tubeQuartic e) w)
  not_quadric : ¬ ∃ (Q : QuadraticForm ℝ D5) (L : D5 →ₗ[ℝ] ℝ) (c : ℝ),
      frontier (tube e) = {w | Q w + L w + c = 0}
  path : IsPathConnected (tube e)
  boundary_path : IsPathConnected (frontier (tube e))
  topology : Nonempty ((↥(roundSphere 1) × ↥(roundBall e)) ≃ₜ ↥(tube e))
  boundary_topology :
    Nonempty ((↥(roundSphere 1) × ↥(roundSphere e)) ≃ₜ ↥(frontier (tube e)))

theorem tube_geometry {e : ℝ} (he : 0 < e) (he1 : e < 1) : TubeGeometry e where
  compact := tube_compact he
  interior_nonempty := tube_interior_nonempty he
  smooth := tubeQuartic_smooth e
  sublevel := tube_quartic_sublevel he he1
  boundary := tube_boundary he he1
  regular := by
    intro w hw
    rw [tube_boundary he he1] at hw
    exact quartic_regular he he1 hw
  not_quadric := tube_not_quadric he he1
  path := tube_path he he1
  boundary_path := tube_boundary_path he he1
  topology := ⟨tubeHomeo he he1⟩
  boundary_topology := ⟨tubeBoundaryHomeo he he1⟩

#print axioms tube_geometry
#print axioms tube_not_quadric
#print axioms tubeBoundaryHomeo
#print axioms quartic_regular

end Arnold1987
