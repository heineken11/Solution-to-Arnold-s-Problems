import GeneralTubeAllVolume
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Arnold1987.All
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff
variable {h d : ℕ}

abbrev Ax (d : ℕ) := ℝ × Transverse d
def sqA (x : Ax d) := x.1^2+‖x.2‖^2
def sqE (y : Transverse d) := ‖y‖^2
def tubeFn (x : Ax (h+1)) (y : Transverse d) := (Real.sqrt (sqA x)-1)^2 + sqE y
lemma s3_pos (x : Ax d) : 0 ≤ sqA x := by unfold sqA; positivity
lemma s2_pos (y : Transverse d) : 0 ≤ sqE y := sq_nonneg _
lemma sqA_le_norm (x : Ax d) (R : ℝ) (hr : 0 ≤ R) (hx : sqA x ≤ R^2) :
    ‖x‖ ≤ R := radial_norm_bound _ _ hr (Real.sqrt_le_iff.mpr ⟨hr,hx⟩)

/-!
## A compact domain with connected, regular, nonquadric boundary

All coordinates are real Cartesian coordinates. The product norm used for the
topology by Lean is not used to define the Euclidean spheres below.
-/

/-- A globally smooth defining function obtained by removing the square root. -/
def tubeQuartic (h d : ℕ) (e : ℝ) (w : XY h d) : ℝ :=
  (sqA w.1 + sqE w.2 + 1 - e^2)^2 - 4*sqA w.1

theorem tubeQuartic_smooth (h d : ℕ) (e : ℝ) : ContDiff ℝ ∞ (tubeQuartic h d e) := by
  unfold tubeQuartic sqA sqE
  have ha : ContDiff ℝ ∞ (fun w : XY h d => ‖w.1.2‖^2) :=
    ContDiff.norm_sq ℝ (by fun_prop)
  have hb : ContDiff ℝ ∞ (fun w : XY h d => ‖w.2‖^2) :=
    ContDiff.norm_sq ℝ (by fun_prop)
  fun_prop

private lemma quartic_factor (e : ℝ) (w : XY h d) :
    tubeQuartic h d e w =
      (tubeFn w.1 w.2 - e^2) *
      (sqA w.1 + sqE w.2 + (1 - e^2) + 2 * Real.sqrt (sqA w.1)) := by
  unfold tubeQuartic tubeFn
  have hr := Real.sq_sqrt (s3_pos w.1)
  generalize sqA w.1 = x at *
  generalize Real.sqrt x = r at *
  rw [← hr]
  ring

private lemma quartic_factor_pos {e : ℝ} (he : 0 < e) (he1 : e < 1) (w : XY h d) :
    0 < sqA w.1 + sqE w.2 + (1 - e^2) + 2 * Real.sqrt (sqA w.1) := by
  have h : 0 < 1 - e^2 := by nlinarith
  have hx := s3_pos w.1
  have hy := s2_pos w.2
  positivity

theorem tube_quartic_sublevel (h d : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    tubeAll h d e = {w | tubeQuartic h d e w ≤ 0} := by
  ext w
  change tubeFn w.1 w.2 ≤ e^2 ↔ tubeQuartic h d e w ≤ 0
  rw [quartic_factor, ← sub_nonpos (a := tubeFn w.1 w.2)]
  have hp := quartic_factor_pos he he1 w
  constructor
  · exact fun h => mul_nonpos_of_nonpos_of_nonneg h hp.le
  · exact fun h => le_of_not_gt (fun hn => (mul_pos hn hp).not_ge h)

private lemma quartic_eq_iff {e : ℝ} (he : 0 < e) (he1 : e < 1) (w : XY h d) :
    tubeQuartic h d e w = 0 ↔ tubeFn w.1 w.2 = e^2 := by
  rw [quartic_factor, mul_eq_zero, or_iff_left (quartic_factor_pos he he1 w).ne', sub_eq_zero]

private lemma radius_pos {e : ℝ} (he : 0 < e) (he1 : e < 1) {w : XY h d}
    (hw : tubeFn w.1 w.2 ≤ e^2) : 0 < Real.sqrt (sqA w.1) := by
  unfold tubeFn at hw
  have h := bound2 (Real.sqrt (sqA w.1)-1) e he.le (by linarith [s2_pos w.2])
  linarith [(abs_le.mp h).1]

private lemma sqA_scale (s : ℝ) (x : Ax d) : sqA (s • x) = s^2 * sqA x := by
  simp [sqA,norm_smul, mul_pow, sq_abs]
  ring

private lemma sqE_scale (s : ℝ) (x : Transverse d) : sqE (s • x) = s^2 * sqE x := by
  simp [sqE,norm_smul, mul_pow, sq_abs]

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

private lemma quartic_line {w : XY h d} {e r : ℝ} (hr : 0 < r)
    (hx : sqA w.1 = r^2) (hy : (r-1)^2 + sqE w.2 = e^2) (t : ℝ) :
    tubeQuartic h d e (((1+t*(r-1))/r) • w.1, t • w.2) =
     (e^2 * (t^2-1)) * (4*(1+t*(r-1)) + e^2*(t^2-1)) := by
  simp only [tubeQuartic, sqA_scale, sqE_scale, hx]
  have hx' : ((1+t*(r-1))/r)^2*r^2 = (1+t*(r-1))^2 := by field_simp
  rw [hx', ← hy]
  ring

theorem quartic_regular {e : ℝ} (he : 0 < e) (he1 : e < 1) {w : XY h d}
    (hw : tubeQuartic h d e w = 0) : Function.Surjective (fderiv ℝ (tubeQuartic h d e) w) := by
  have hy := (quartic_eq_iff he he1 w).mp hw
  let r := Real.sqrt (sqA w.1)
  have hr : 0 < r := radius_pos he he1 hy.le
  let γ : ℝ → XY h d := fun t => (((1+t*(r-1))/r) • w.1, t • w.2)
  have hγ : w = γ 1 := by simp [γ, div_self hr.ne']
  have hd : DifferentiableAt ℝ γ 1 := by unfold γ; fun_prop
  have hf := ((tubeQuartic_smooth h d e).differentiable (by simp) w).hasFDerivAt
  have hc := hf.comp_hasDerivAt_of_eq 1 hd.hasDerivAt hγ
  have hid : tubeQuartic h d e ∘ γ =
      fun t : ℝ => (e^2 * (t^2-1)) * (4*(1+t*(r-1)) + e^2*(t^2-1)) := by
    funext t
    exact quartic_line hr (Real.sq_sqrt (s3_pos w.1)).symm hy t
  rw [hid] at hc
  have hval := hc.unique scalar_deriv
  intro c
  refine ⟨(c / (8*e^2*r)) • deriv γ 1, ?_⟩
  rw [map_smul, hval, smul_eq_mul, div_mul_cancel₀ _ (by positivity)]

theorem tube_boundary (h d : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    frontier (tubeAll h d e) = {w | tubeQuartic h d e w = 0} := by
  rw [tube_quartic_sublevel h d he he1]
  refine Subset.antisymm
    (frontier_le_subset_eq (tubeQuartic_smooth h d e).continuous continuous_const) ?_
  intro w hw
  change tubeQuartic h d e w = 0 at hw
  refine ⟨subset_closure (show tubeQuartic h d e w ≤ 0 from hw.le), ?_⟩
  intro hi
  have hm : IsMaxOn (tubeQuartic h d e) {x | tubeQuartic h d e x ≤ 0} w :=
    fun x hx => le_trans hx hw.ge
  have hzero := (hm.isLocalMax (mem_interior_iff_mem_nhds.mp hi)).fderiv_eq_zero
  obtain ⟨v,hv⟩ := quartic_regular he he1 hw 1
  simp [hzero] at hv

theorem mem_tube_boundary (h d : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) (w : XY h d) :
    w ∈ frontier (tubeAll h d e) ↔ tubeFn w.1 w.2 = e^2 := by
  rw [tube_boundary h d he he1, Set.mem_setOf, quartic_eq_iff he he1]

private def axis (h d : ℕ) : XY h d := ((1,0),0)

theorem tube_interior_nonempty (h d : ℕ) {e : ℝ} (he : 0 < e) : (interior (tubeAll h d e)).Nonempty := by
  let U := {w : XY h d | tubeFn w.1 w.2 < e^2}
  have ho : IsOpen U := by
    unfold U tubeFn sqA sqE
    exact isOpen_lt (by fun_prop) continuous_const
  have hsub : U ⊆ tubeAll h d e := by
    intro w hw
    exact (show tubeFn w.1 w.2 < e^2 from hw).le
  refine ⟨axis h d, interior_maximal hsub ho ?_⟩
  simp [U, axis, tubeFn, sqE, sqA]
  positivity

private theorem tube_axis (h d : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) (t : ℝ) :
    t • axis h d ∈ frontier (tubeAll h d e) ↔ (|t|-1)^2=e^2 := by
  rw [mem_tube_boundary h d he he1]
  simp [tubeFn, sqA, sqE, axis, Real.sqrt_sq_eq_abs]

/-- Every affine quadratic equation vanishing at the four axial intersections
also vanishes at the origin, which is not on the surface. -/
theorem tube_not_quadric (h d : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ¬ ∃ (Q : QuadraticForm ℝ (XY h d)) (L : XY h d →ₗ[ℝ] ℝ) (c : ℝ),
      frontier (tubeAll h d e) = {w | Q w + L w + c = 0} := by
  rintro ⟨Q,L,c,heq⟩
  have had (t : ℝ) (ht : (|t|-1)^2=e^2) :
      t*t*Q (axis h d) + t*L (axis h d) + c = 0 := by
    have hm := (tube_axis h d he he1 t).mpr ht
    rw [heq, mem_setOf, QuadraticMap.map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hm
    exact hm
  have h₁ := had (1+e) (by rw [abs_of_pos (by linarith)]; ring)
  have h₂ := had (-(1+e)) (by rw [abs_neg, abs_of_pos (by linarith)]; ring)
  have h₃ := had (1-e) (by rw [abs_of_pos (by linarith)]; ring)
  have h₄ := had (-(1-e)) (by rw [abs_neg, abs_of_pos (by linarith)]; ring)
  have hq : Q (axis h d) = 0 := by
    apply (mul_eq_zero.mp (show (8*e)*Q (axis h d) = 0 by linear_combination h₁+h₂-h₃-h₄)).resolve_left
    positivity
  rw [hq] at h₁ h₂
  have hc : c = 0 := by linear_combination h₁/2+h₂/2
  have hz : (0:ℝ) • axis h d ∈ frontier (tubeAll h d e) := by
    rw [heq, mem_setOf]
    simp [hc]
  rw [tube_axis h d he he1, abs_zero] at hz
  nlinarith

/-- Euclidean sphere and solid ball in the Cartesian coordinates of the integral. -/
def roundSphere (d : ℕ) (r : ℝ) : Set (Ax d) := {z | sqA z = r^2}
def roundBall (d : ℕ) (r : ℝ) : Set (Ax d) := {z | sqA z ≤ r^2}

lemma sphere_subset_ball (d : ℕ) (r : ℝ) : roundSphere d r ⊆ roundBall d r :=
  fun _ hz => le_of_eq (show sqA _ = r^2 from hz)

lemma sphere_compact (d : ℕ) {r : ℝ} (hr : 0 < r) : IsCompact (roundSphere d r) := by
  apply compact_of_box r
  · unfold roundSphere sqA
    exact isClosed_eq (by fun_prop) continuous_const
  · exact fun z hz => sqA_le_norm z r hr.le (sphere_subset_ball d r hz)

lemma ball_compact (d : ℕ) {r : ℝ} (hr : 0 < r) : IsCompact (roundBall d r) := by
  apply compact_of_box r
  · unfold roundBall sqA
    exact isClosed_le (by fun_prop) continuous_const
  · exact fun z hz => sqA_le_norm z r hr.le hz

lemma ball_path (d : ℕ) (r : ℝ) : IsPathConnected (roundBall d r) := by
  have h : StarConvex ℝ (0:Ax d) (roundBall d r) := by
    refine starConvex_zero_iff.mpr ?_
    intro z hz a ha hb
    change sqA (a • z) ≤ r^2
    rw [sqA_scale]
    have h₁ : a^2 ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_left (s3_pos z) h₁).trans hz
  apply h.isPathConnected
  simpa [roundBall, sqA] using sq_nonneg r

lemma sphere_path (d : ℕ) (hd : 0<d) {r : ℝ} (hr : 0 < r) : IsPathConnected (roundSphere d r) := by
  have hdim : 1 < Module.rank ℝ (Ax d) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [Ax, Transverse, Module.finrank_prod]; omega
  let f : Ax d → Ax d := fun x => (r / Real.sqrt (sqA x)) • x
  have hpos : ∀ x ∈ ({(0:Ax d)} : Set (Ax d))ᶜ, Real.sqrt (sqA x) ≠ 0 := by
    intro x hx hzero
    have hs : sqA x = 0 := by simpa [hzero] using (Real.sq_sqrt (s3_pos x)).symm
    have hn := sqA_le_norm x 0 le_rfl (by simp [hs])
    exact hx (norm_le_zero_iff.mp hn)
  have hc : ContinuousOn f {(0:Ax d)}ᶜ := by
    have hx : Continuous (fun x : Ax d => Real.sqrt (sqA x)) := by unfold sqA; fun_prop
    exact (continuousOn_const.div hx.continuousOn hpos).smul continuousOn_id
  have him : f '' {(0:Ax d)}ᶜ = roundSphere d r := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      change sqA ((r / Real.sqrt (sqA x)) • x) = r^2
      rw [sqA_scale, div_pow]
      have hne := pow_ne_zero 2 (hpos x hx)
      have hs := Real.sq_sqrt (s3_pos x)
      rw [hs] at hne ⊢
      exact div_mul_cancel₀ _ hne
    · intro x hx
      change sqA x = r^2 at hx
      refine ⟨x, ?_, ?_⟩
      · intro hh
        obtain rfl : x = 0 := hh
        have h₀ : sqA (0:Ax d) = 0 := by simp [sqA]
        nlinarith
      · simp [f, hx, Real.sqrt_sq hr.le, div_self hr.ne']
  rw [← him]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hdim 0).image' hc

private def tubeOffset (w : XY h d) : Ax d := (Real.sqrt (sqA w.1) - 1, w.2)
private def tubeRadial (w : XY h d) : Ax (h+1) := (Real.sqrt (sqA w.1))⁻¹ • w.1
private def tubePoint (x : Ax (h+1)) (z : Ax d) : XY h d := ((1 + z.1) • x, z.2)

private lemma sqA_tubeOffset (w : XY h d) : sqA (tubeOffset w) = tubeFn w.1 w.2 := by
  simp only [tubeOffset, sqA, tubeFn, sqE]

private lemma core_radius {e : ℝ} (he : 0 < e) (he1 : e < 1)
    {x : Ax (h+1)} {z : Ax d} (hx : x ∈ roundSphere (h+1) 1) (hz : z ∈ roundBall d e) :
    Real.sqrt (sqA (tubePoint x z).1) = 1 + z.1 ∧ 0 < 1 + z.1 := by
  have h : |z.1| ≤ e := by
    apply bound2 _ _ he.le
    change z.1^2 + ‖z.2‖^2 ≤ e^2 at hz
    linarith [sq_nonneg ‖z.2‖]
  have hpos : 0 < 1+z.1 := by linarith [(abs_le.mp h).1]
  change sqA x = 1^2 at hx
  refine ⟨?_,hpos⟩
  simp [tubePoint, sqA_scale, hx, Real.sqrt_sq hpos.le]

private lemma offset_point {e : ℝ} (he : 0 < e) (he1 : e < 1)
    {x : Ax (h+1)} {z : Ax d} (hx : x ∈ roundSphere (h+1) 1) (hz : z ∈ roundBall d e) :
    tubeOffset (tubePoint x z) = z := by
  unfold tubeOffset
  rw [(core_radius he he1 hx hz).1]
  simp [tubePoint]

private lemma radial_point {e : ℝ} (he : 0 < e) (he1 : e < 1)
    {x : Ax (h+1)} {z : Ax d} (hx : x ∈ roundSphere (h+1) 1) (hz : z ∈ roundBall d e) :
    tubeRadial (tubePoint x z) = x := by
  obtain ⟨h,hpos⟩ := core_radius he he1 hx hz
  unfold tubeRadial
  rw [h]
  exact inv_smul_smul₀ hpos.ne' x

private lemma point_radial_offset {w : XY h d} (h : 0 < Real.sqrt (sqA w.1)) :
    tubePoint (tubeRadial w) (tubeOffset w) = w := by
  simp [tubePoint, tubeOffset, tubeRadial, smul_inv_smul₀ h.ne']

private lemma radial_mem {w : XY h d} (hr : 0 < Real.sqrt (sqA w.1)) :
    tubeRadial w ∈ roundSphere (h+1) 1 := by
  change sqA (tubeRadial w) = 1^2
  have hsq := pow_ne_zero 2 hr.ne'
  rw [tubeRadial, sqA_scale, inv_pow, Real.sq_sqrt (s3_pos w.1)] 
  rw [Real.sq_sqrt (s3_pos w.1)] at hsq
  exact (inv_mul_cancel₀ hsq).trans (one_pow 2).symm

private def offsetMap {e : ℝ} (he : 0 < e) (he1 : e < 1)
    {K : Set (Ax d)} {T : Set (XY h d)} (hk : K ⊆ roundBall d e)
    (ht : ∀ w, w ∈ T ↔ tubeOffset w ∈ K) :
    (↥(roundSphere (h+1) 1) × ↥K) → ↥T :=
  fun x => ⟨@tubePoint h d x.1.val x.2.val, (ht _).mpr (by
    rw [@offset_point h d e he he1 x.1.val x.2.val x.1.property (hk x.2.property)]
    exact x.2.property)⟩

private theorem offsetMap_bij {e : ℝ} (he : 0 < e) (he1 : e < 1)
    {K : Set (Ax d)} {T : Set (XY h d)} (hk : K ⊆ roundBall d e)
    (ht : ∀ w, w ∈ T ↔ tubeOffset w ∈ K) :
    Function.Bijective (offsetMap he he1 hk ht) := by
  constructor
  · intro x y heq
    have hh : tubePoint x.1.val x.2.val = tubePoint y.1.val y.2.val := congrArg Subtype.val heq
    have hr := congrArg (@tubeRadial h d) hh
    have ho := congrArg (@tubeOffset h d) hh
    rw [radial_point he he1 x.1.property (hk x.2.property),
      radial_point he he1 y.1.property (hk y.2.property)] at hr
    rw [offset_point he he1 x.1.property (hk x.2.property),
      offset_point he he1 y.1.property (hk y.2.property)] at ho
    exact Prod.ext (Subtype.ext hr) (Subtype.ext ho)
  · intro w
    have hp : 0 < Real.sqrt (sqA w.val.1) := by
      apply radius_pos he he1 (w := w.val)
      rw [← sqA_tubeOffset w.val]
      exact hk ((ht _).mp w.property)
    refine ⟨(⟨tubeRadial w.val, radial_mem hp⟩, ⟨tubeOffset w.val, (ht _).mp w.property⟩),?_⟩
    exact Subtype.ext (point_radial_offset hp)

/-- The same parametrization works for the solid tube and for its boundary.
We restrict the offset to a compact subset of the closed offset ball. -/
private def tubeHomeoOn {e : ℝ} (he : 0 < e) (he1 : e < 1)
    {K : Set (Ax d)} {T : Set (XY h d)} (hc : IsCompact K) (hk : K ⊆ roundBall d e)
    (ht : ∀ w, w ∈ T ↔ tubeOffset w ∈ K) :
    (↥(roundSphere (h+1) 1) × ↥K) ≃ₜ ↥T := by
  let F := Equiv.ofBijective _ (offsetMap_bij he he1 hk ht)
  haveI : CompactSpace ↥(roundSphere (h+1) 1) :=
    isCompact_iff_compactSpace.mp (sphere_compact (h+1) one_pos)
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hc
  refine Continuous.homeoOfEquivCompactToT2 (f := F) ?_
  have hh : Continuous (fun x : ↥(roundSphere (h+1) 1) × ↥K => tubePoint x.1.val x.2.val) := by
    unfold tubePoint
    fun_prop
  exact hh.subtype_mk (fun x => (F x).property)

/-- The body is homeomorphic to a sphere times a solid ball. -/
def tubeHomeo (h d : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    (↥(roundSphere (h+1) 1) × ↥(roundBall d e)) ≃ₜ ↥(tubeAll h d e) :=
  tubeHomeoOn he he1 (ball_compact d he) (Subset.refl _) (by
    intro w
    change tubeFn w.1 w.2 ≤ e^2 ↔ sqA (tubeOffset w) ≤ e^2
    rw [sqA_tubeOffset])

/-- Its boundary is homeomorphic to the product of two spheres. -/
def tubeBoundaryHomeo (h d : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    (↥(roundSphere (h+1) 1) × ↥(roundSphere d e)) ≃ₜ ↥(frontier (tubeAll h d e)) :=
  tubeHomeoOn he he1 (sphere_compact d he) (sphere_subset_ball d e) (by
    intro w
    rw [mem_tube_boundary h d he he1]
    change tubeFn w.1 w.2 = e^2 ↔ sqA (tubeOffset w) = e^2
    rw [sqA_tubeOffset])

local instance pathProd {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [PathConnectedSpace U] [PathConnectedSpace V] : PathConnectedSpace (U × V) where
  nonempty := by
    obtain ⟨u⟩ := PathConnectedSpace.nonempty (X := U)
    obtain ⟨v⟩ := PathConnectedSpace.nonempty (X := V)
    exact ⟨(u,v)⟩
  joined x y := ⟨(PathConnectedSpace.somePath x.1 y.1).prod
    (PathConnectedSpace.somePath x.2 y.2)⟩

theorem tube_path (h d : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) : IsPathConnected (tubeAll h d e) := by
  haveI := isPathConnected_iff_pathConnectedSpace.mp (sphere_path (h+1) (by omega) (r := 1) one_pos)
  haveI := isPathConnected_iff_pathConnectedSpace.mp (ball_path d e)
  let H := tubeHomeo h d he he1
  exact isPathConnected_iff_pathConnectedSpace.mpr (H.surjective.pathConnectedSpace H.continuous)

theorem tube_boundary_path (h d : ℕ) (hd : 0<d) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    IsPathConnected (frontier (tubeAll h d e)) := by
  haveI := isPathConnected_iff_pathConnectedSpace.mp (sphere_path (h+1) (by omega) (r := 1) one_pos)
  haveI := isPathConnected_iff_pathConnectedSpace.mp (sphere_path d hd he)
  let H := tubeBoundaryHomeo h d he he1
  exact isPathConnected_iff_pathConnectedSpace.mpr (H.surjective.pathConnectedSpace H.continuous)

/-- The properties of the actual Cartesian domain used by the volume integral.
The regular level-set description gives smoothness of the entire boundary. -/
structure TubeGeometry (h d : ℕ) (e : ℝ) : Prop where
  compact : IsCompact (tubeAll h d e)
  interior_nonempty : (interior (tubeAll h d e)).Nonempty
  smooth : ContDiff ℝ ∞ (tubeQuartic h d e)
  sublevel : tubeAll h d e = {w | tubeQuartic h d e w ≤ 0}
  boundary : frontier (tubeAll h d e) = {w | tubeQuartic h d e w = 0}
  regular : ∀ w ∈ frontier (tubeAll h d e), Function.Surjective (fderiv ℝ (tubeQuartic h d e) w)
  not_quadric : ¬ ∃ (Q : QuadraticForm ℝ (XY h d)) (L : XY h d →ₗ[ℝ] ℝ) (c : ℝ),
      frontier (tubeAll h d e) = {w | Q w + L w + c = 0}
  path : IsPathConnected (tubeAll h d e)
  boundary_path : IsPathConnected (frontier (tubeAll h d e))
  topology : Nonempty ((↥(roundSphere (h+1) 1) × ↥(roundBall d e)) ≃ₜ ↥(tubeAll h d e))
  boundary_topology :
    Nonempty ((↥(roundSphere (h+1) 1) × ↥(roundSphere d e)) ≃ₜ ↥(frontier (tubeAll h d e)))

theorem tube_geometry (h d : ℕ) (hd : 0<d) {e : ℝ} (he : 0 < e) (he1 : e < 1) : TubeGeometry h d e where
  compact := tubeAll_compact h d he
  interior_nonempty := tube_interior_nonempty h d he
  smooth := tubeQuartic_smooth h d e
  sublevel := tube_quartic_sublevel h d he he1
  boundary := tube_boundary h d he he1
  regular := by
    intro w hw
    rw [tube_boundary h d he he1] at hw
    exact quartic_regular he he1 hw
  not_quadric := tube_not_quadric h d he he1
  path := tube_path h d he he1
  boundary_path := tube_boundary_path h d hd he he1
  topology := ⟨tubeHomeo h d he he1⟩
  boundary_topology := ⟨tubeBoundaryHomeo h d he he1⟩

#print axioms tube_geometry
#print axioms tube_not_quadric
#print axioms tubeBoundaryHomeo
#print axioms quartic_regular

end Arnold1987.All
