import IterDouble
import GeneralTubeGeometry

/-! Regularity and topology of the double tube in its Cartesian ambient space. -/
noncomputable section
namespace Arnold1987.Iter
open Set Filter Topology
open scoped ContDiff
open Arnold1987.All (sqA roundSphere roundBall)
variable {h d f k : ℕ} {ρ δ : ℝ}

def axisRadius (x : Axis k) := Real.sqrt (sqA x)
def direction (x : Axis k) := (axisRadius x)⁻¹ • x

def middle (w : Ambient h d f) : Axis (d+1) := (axisRadius w.1 - 1,w.2.1)
def lastOffset (ρ : ℝ) (w : Ambient h d f) : Axis f := (axisRadius (middle w) - ρ,w.2.2)
def doubleFn (ρ : ℝ) (w : Ambient h d f) := sqA (lastOffset ρ w)

theorem double_mem (w : Ambient h d f) : w ∈ doubleTube h d f ρ δ ↔ doubleFn ρ w ≤ δ^2 := Iff.rfl

theorem double_cont (h d f : ℕ) (ρ : ℝ) : Continuous (doubleFn ρ : Ambient h d f → ℝ) := by
  unfold doubleFn lastOffset middle axisRadius sqA
  fun_prop

private lemma first_bound (x : Axis k) : |x.1| ≤ axisRadius x := by
  apply bound2 _ _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (All.s3_pos x)]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma radius_le {x : Axis k} (h : sqA x ≤ δ^2) (hp : 0 < δ) :
    axisRadius x ≤ δ := Real.sqrt_le_iff.mpr ⟨hp.le,h⟩

private lemma radii (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1)
    {w : Ambient h d f} (hw : doubleFn ρ w ≤ δ^2) :
    0 < axisRadius w.1 ∧ 0 < axisRadius (middle w) := by
  have hm := abs_le.mp ((first_bound (lastOffset ρ w)).trans (radius_le hw hp))
  have hx := abs_le.mp (first_bound (middle w))
  change -δ ≤ axisRadius (middle w) - ρ ∧ axisRadius (middle w) - ρ ≤ δ at hm
  change -axisRadius (middle w) ≤ axisRadius w.1 - 1 ∧ _ at hx
  constructor <;> linarith

private lemma scale_axis (c : ℝ) (x : Axis k) : sqA (c • x) = c^2 * sqA x := by
  simp [sqA,norm_smul,mul_pow,sq_abs]
  ring

private lemma unit_direction {x : Axis k} (hx : 0 < axisRadius x) :
    direction x ∈ roundSphere k 1 := by
  change sqA (direction x) = 1^2
  have hsq : axisRadius x ^ 2 = sqA x := Real.sq_sqrt (All.s3_pos _)
  rw [direction,scale_axis,← hsq,inv_pow,inv_mul_cancel₀ (by positivity),one_pow]

private lemma magnitude {x : Axis k} (hx : x ∈ roundSphere k 1) {r : ℝ} (hr : 0 < r) :
    axisRadius (r • x) = r := by
  change sqA x = 1^2 at hx
  rw [axisRadius,scale_axis,hx,one_pow,mul_one,Real.sqrt_sq hr.le]

def place (ρ : ℝ) (x : Axis (h+1)) (y : Axis (d+1)) (z : Axis f) : Ambient h d f :=
  ((1+(ρ+z.1)*y.1) • x, ((ρ+z.1) • y.2, z.2))

private lemma place_pos {y : Axis (d+1)} (hy : y ∈ roundSphere (d+1) 1) {z : Axis f}
    (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1) (hz : z ∈ roundBall f δ) :
    0 < ρ+z.1 ∧ 0 < 1+(ρ+z.1)*y.1 := by
  have hv := abs_le.mp ((first_bound z).trans (radius_le hz hp))
  have hu := abs_le.mp ((first_bound y).trans
    (radius_le (le_of_eq (show sqA y = 1^2 from hy)) one_pos))
  have hr : 0 < ρ+z.1 := by linarith
  exact ⟨hr,by nlinarith [mul_le_mul_of_nonneg_left hu.1 hr.le]⟩

private lemma place_eval {x : Axis (h+1)} {y : Axis (d+1)} {z : Axis f}
    (hx : x ∈ roundSphere (h+1) 1) (hy : y ∈ roundSphere (d+1) 1)
    (hu : 0 < ρ+z.1) (hv : 0 < 1+(ρ+z.1)*y.1) :
    direction (place ρ x y z).1 = x ∧ direction (middle (place ρ x y z)) = y ∧
      lastOffset ρ (place ρ x y z) = z := by
  have hm : middle (place ρ x y z) = (ρ+z.1) • y := by
    simp [middle,place,magnitude hx hv]
    rfl
  rw [lastOffset,hm, magnitude hy hu]
  refine ⟨?_,?_,?_⟩
  · exact (congrArg (fun r : ℝ => r⁻¹ • ((1+(ρ+z.1)*y.1) • x)) (magnitude hx hv)).trans
      (inv_smul_smul₀ hv.ne' x)
  · rw [direction,magnitude hy hu,inv_smul_smul₀ hu.ne']
  · simp [place]

private lemma place_back (ρ : ℝ) {w : Ambient h d f}
    (hx : 0 < axisRadius w.1) (hy : 0 < axisRadius (middle w)) :
    place ρ (direction w.1) (direction (middle w)) (lastOffset ρ w) = w := by
  have he : ρ + (lastOffset ρ w).1 = axisRadius (middle w) := by simp [lastOffset]
  have h1 : 1 + axisRadius (middle w) * (direction (middle w)).1 = axisRadius w.1 := by
    rw [← smul_eq_mul,← Prod.smul_fst,direction,smul_inv_smul₀ hy.ne']
    simp [middle]
  unfold place
  rw [he,h1,← Prod.smul_snd,direction,direction,smul_inv_smul₀ hx.ne',smul_inv_smul₀ hy.ne']
  rfl

private theorem sq_smooth (k : ℕ) : ContDiff ℝ ∞ (sqA : Axis k → ℝ) :=
  (contDiff_fst.pow 2).add (ContDiff.norm_sq ℝ contDiff_snd)

private theorem axis_smooth {x : Axis k} (h : 0 < axisRadius x) :
    ContDiffAt ℝ ∞ axisRadius x :=
  (sq_smooth k).contDiffAt.sqrt (Real.sqrt_pos.mp h).ne'

theorem double_smooth (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1)
    {w : Ambient h d f} (hw : w ∈ doubleTube h d f ρ δ) :
    ContDiffAt ℝ ∞ (doubleFn ρ) w := by
  obtain ⟨hx,hy⟩ := radii hp hρ hs ((double_mem w).mp hw)
  have hm : ContDiffAt ℝ ∞ middle w :=
    (((axis_smooth hx).comp w contDiffAt_fst).sub contDiffAt_const).prodMk
      (contDiffAt_fst.comp w contDiffAt_snd)
  have ho : ContDiffAt ℝ ∞ (lastOffset ρ) w :=
    (((axis_smooth hy).comp w hm).sub contDiffAt_const).prodMk
      (contDiffAt_snd.comp w contDiffAt_snd)
  exact (sq_smooth f).contDiffAt.comp w ho

/-- Dilating the final normal displacement gives a direction of nonzero
derivative at every point of the boundary. -/
theorem double_regular (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1)
    {w : Ambient h d f} (hw : doubleFn ρ w = δ^2) :
    Function.Surjective (fderiv ℝ (doubleFn ρ) w) := by
  obtain ⟨hx,hy⟩ := radii hp hρ hs hw.le
  let x := direction w.1
  let y := direction (middle w)
  let z := lastOffset ρ w
  have hx' : x ∈ roundSphere (h+1) 1 := unit_direction hx
  have hy' : y ∈ roundSphere (d+1) 1 := unit_direction hy
  have hz : z ∈ roundBall f δ := hw.le
  let γ (t : ℝ) := place ρ x y (t • z)
  have hγ : w = γ 1 := by rw [show γ 1 = place ρ x y z by simp [γ],place_back ρ hx hy]
  have hd : DifferentiableAt ℝ γ 1 := by unfold γ place; fun_prop
  have hf := ((double_smooth hp hρ hs ((double_mem _).mpr hw.le)).differentiableAt
    (by simp)).hasFDerivAt
  have hc := hf.comp_hasDerivAt_of_eq 1 hd.hasDerivAt hγ
  have hs' : HasDerivAt (doubleFn ρ ∘ γ) (2*δ^2) 1 := by
    have hh : HasDerivAt (fun t : ℝ => t^2 * δ^2) (2*δ^2) 1 := by
      simpa using ((hasDerivAt_id' (1:ℝ)).fun_pow 2).mul_const (δ^2)
    apply hh.congr_of_eventuallyEq
    obtain ⟨hu,hv⟩ := place_pos hy' hp hρ hs hz
    have hc₁ : Continuous (fun t : ℝ => ρ+(t • z).1) := by fun_prop
    have hc₂ : Continuous (fun t : ℝ => 1+(ρ+(t • z).1)*y.1) := by fun_prop
    have hu' : 0 < ρ+((1:ℝ) • z).1 := by rwa [one_smul]
    have hv' : 0 < 1+(ρ+((1:ℝ) • z).1)*y.1 := by rwa [one_smul]
    filter_upwards [hc₁.continuousAt.eventually (eventually_gt_nhds hu'),
      hc₂.continuousAt.eventually (eventually_gt_nhds hv')] with t ht ht'
    change sqA (lastOffset ρ (place ρ x y (t • z))) = t^2*δ^2
    rw [(place_eval hx' hy' ht ht').2.2,scale_axis]
    exact congrArg (fun u => t^2 * u) hw
  have hval := hc.unique hs'
  intro c
  refine ⟨(c/(2*δ^2)) • deriv γ 1, ?_⟩
  rw [map_smul,hval,smul_eq_mul,div_mul_cancel₀ _ (by positivity)]

theorem double_boundary (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1) (w : Ambient h d f) :
    w ∈ frontier (doubleTube h d f ρ δ) ↔ doubleFn ρ w = δ^2 := by
  constructor
  · intro hw
    exact frontier_le_subset_eq (double_cont h d f ρ) continuous_const hw
  · intro hw
    refine ⟨subset_closure ((double_mem w).mpr hw.le), ?_⟩
    intro hi
    have hm : IsMaxOn (doubleFn ρ) (doubleTube h d f ρ δ) w :=
      fun x hx => le_trans ((double_mem x).mp hx) hw.ge
    have hzero := (hm.isLocalMax (mem_interior_iff_mem_nhds.mp hi)).fderiv_eq_zero
    obtain ⟨v,hv⟩ := double_regular hp hρ hs hw 1
    simp [hzero] at hv

#print axioms double_boundary


abbrev Factors (h d : ℕ) {f : ℕ} (K : Set (Axis f)) :=
  ↥(roundSphere (h+1) 1) × ↥(roundSphere (d+1) 1) × ↥K

private def place_map (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1)
    {K : Set (Axis f)} {T : Set (Ambient h d f)} (hk : K ⊆ roundBall f δ)
    (ht : ∀ w, w ∈ T ↔ lastOffset ρ w ∈ K) : Factors h d K → ↥T :=
  fun p => ⟨place ρ p.1.val p.2.1.val p.2.2.val, (ht _).mpr (by
    obtain ⟨hu,hv⟩ := place_pos p.2.1.property hp hρ hs (hk p.2.2.property)
    rw [(place_eval p.1.property p.2.1.property hu hv).2.2]
    exact p.2.2.property)⟩

private theorem place_bij (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1)
    {K : Set (Axis f)} {T : Set (Ambient h d f)} (hk : K ⊆ roundBall f δ)
    (ht : ∀ w, w ∈ T ↔ lastOffset ρ w ∈ K) :
    Function.Bijective (place_map hp hρ hs hk ht) := by
  constructor
  · intro p q he
    have hh : place ρ p.1.val p.2.1.val p.2.2.val =
        place ρ q.1.val q.2.1.val q.2.2.val := congrArg Subtype.val he
    obtain ⟨hu,hv⟩ := place_pos p.2.1.property hp hρ hs (hk p.2.2.property)
    obtain ⟨hu',hv'⟩ := place_pos q.2.1.property hp hρ hs (hk q.2.2.property)
    have h₁ := place_eval p.1.property p.2.1.property hu hv
    have h₂ := place_eval q.1.property q.2.1.property hu' hv'
    rw [hh] at h₁
    exact Prod.ext (Subtype.ext (h₁.1.symm.trans h₂.1)) (Prod.ext
      (Subtype.ext (h₁.2.1.symm.trans h₂.2.1)) (Subtype.ext (h₁.2.2.symm.trans h₂.2.2)))
  · intro w
    have hv := (ht w.val).mp w.property
    have hw : doubleFn ρ w.val ≤ δ^2 := hk hv
    obtain ⟨hx,hy⟩ := radii hp hρ hs hw
    exact ⟨(⟨_,unit_direction hx⟩,⟨_,unit_direction hy⟩,⟨_,hv⟩),Subtype.ext (place_back ρ hx hy)⟩

private def place_homeo (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1)
    {K : Set (Axis f)} {T : Set (Ambient h d f)} (hk : K ⊆ roundBall f δ) (hc : IsCompact K)
    (ht : ∀ w, w ∈ T ↔ lastOffset ρ w ∈ K) : Factors h d K ≃ₜ ↥T := by
  let E := Equiv.ofBijective _ (place_bij hp hρ hs hk ht)
  haveI : CompactSpace ↥(roundSphere (h+1) 1) :=
    isCompact_iff_compactSpace.mp (All.sphere_compact _ one_pos)
  haveI : CompactSpace ↥(roundSphere (d+1) 1) :=
    isCompact_iff_compactSpace.mp (All.sphere_compact _ one_pos)
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hc
  refine Continuous.homeoOfEquivCompactToT2 (f:=E) ?_
  have hcont : Continuous (fun p : Factors h d K => place ρ p.1.val p.2.1.val p.2.2.val) := by
    unfold place
    fun_prop
  exact hcont.subtype_mk (fun p => (E p).property)

/-- The closed body has two sphere factors and a ball factor. -/
def doubleHomeo (h d f : ℕ) (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1) :
    Factors h d (roundBall f δ) ≃ₜ ↥(doubleTube h d f ρ δ) :=
  place_homeo hp hρ hs (Subset.refl _) (All.ball_compact f hp) (fun _ => Iff.rfl)

/-- Its boundary is a product of three spheres of dimensions
2(h+1), 2(d+1), and 2f. -/
def doubleBoundaryHomeo (h d f : ℕ) (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1) :
    Factors h d (roundSphere f δ) ≃ₜ ↥(frontier (doubleTube h d f ρ δ)) :=
  place_homeo hp hρ hs (All.sphere_subset_ball f δ) (All.sphere_compact f hp)
    (double_boundary hp hρ hs)

theorem double_compact (h d f : ℕ) (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1) :
    IsCompact (doubleTube h d f ρ δ) := by
  haveI : CompactSpace ↥(roundSphere (h+1) 1) :=
    isCompact_iff_compactSpace.mp (All.sphere_compact _ one_pos)
  haveI : CompactSpace ↥(roundSphere (d+1) 1) :=
    isCompact_iff_compactSpace.mp (All.sphere_compact _ one_pos)
  haveI : CompactSpace ↥(roundBall f δ) := isCompact_iff_compactSpace.mp (All.ball_compact f hp)
  exact isCompact_iff_compactSpace.mpr (doubleHomeo h d f hp hρ hs).compactSpace

#print axioms doubleBoundaryHomeo
#print axioms double_compact


local instance factorPath {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [PathConnectedSpace U] [PathConnectedSpace V] : PathConnectedSpace (U × V) where
  nonempty := by
    obtain ⟨u⟩ := PathConnectedSpace.nonempty (X := U)
    obtain ⟨v⟩ := PathConnectedSpace.nonempty (X := V)
    exact ⟨(u,v)⟩
  joined x y := ⟨(PathConnectedSpace.somePath x.1 y.1).prod (PathConnectedSpace.somePath x.2 y.2)⟩

theorem double_path (h d f : ℕ) (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1) :
    IsPathConnected (doubleTube h d f ρ δ) := by
  haveI := isPathConnected_iff_pathConnectedSpace.mp (All.sphere_path (h+1) (by omega) one_pos)
  haveI := isPathConnected_iff_pathConnectedSpace.mp (All.sphere_path (d+1) (by omega) one_pos)
  haveI := isPathConnected_iff_pathConnectedSpace.mp (All.ball_path f δ)
  let H := doubleHomeo h d f hp hρ hs
  exact isPathConnected_iff_pathConnectedSpace.mpr (H.surjective.pathConnectedSpace H.continuous)

theorem double_boundary_path (h d f : ℕ) (hf : 0<f) (hp : 0 < δ) (hρ : δ < ρ)
    (hs : ρ+δ < 1) : IsPathConnected (frontier (doubleTube h d f ρ δ)) := by
  haveI := isPathConnected_iff_pathConnectedSpace.mp (All.sphere_path (h+1) (by omega) one_pos)
  haveI := isPathConnected_iff_pathConnectedSpace.mp (All.sphere_path (d+1) (by omega) one_pos)
  haveI := isPathConnected_iff_pathConnectedSpace.mp (All.sphere_path f hf hp)
  let H := doubleBoundaryHomeo h d f hp hρ hs
  exact isPathConnected_iff_pathConnectedSpace.mpr (H.surjective.pathConnectedSpace H.continuous)

private def pole (h d f : ℕ) : Ambient h d f := ((1,0),0,0)

private lemma double_axis (h d f : ℕ) (ρ t : ℝ) :
    doubleFn ρ (t • pole h d f) = (|(|t|-1)|-ρ)^2 := by
  simp [doubleFn,lastOffset,middle,axisRadius,pole,sqA,Real.sqrt_sq_eq_abs]

theorem double_interior (h d f : ℕ) (hp : 0 < δ) (hρ : δ < ρ) :
    (interior (doubleTube h d f ρ δ)).Nonempty := by
  let U := {w : Ambient h d f | doubleFn ρ w < δ^2}
  have ho : IsOpen U := isOpen_lt (double_cont h d f ρ) continuous_const
  have hm : U ⊆ doubleTube h d f ρ δ := fun w hw =>
    (double_mem w).mpr (show doubleFn ρ w < δ^2 from hw).le
  refine ⟨(1+ρ) • pole h d f,interior_maximal hm ho ?_⟩
  change doubleFn ρ ((1+ρ) • pole h d f) < δ^2
  rw [double_axis,abs_of_pos (show 0 < 1+ρ by linarith),add_sub_cancel_left,
    abs_of_pos (by linarith : 0 < ρ),sub_self]
  nlinarith

theorem double_not_quadric (h d f : ℕ) (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1) :
    ¬ ∃ (Q : QuadraticForm ℝ (Ambient h d f)) (L : Ambient h d f →ₗ[ℝ] ℝ) (c : ℝ),
      frontier (doubleTube h d f ρ δ) = {w | Q w + L w + c = 0} := by
  rintro ⟨Q,L,c,heq⟩
  let x := pole h d f
  have had (t : ℝ) (ht : |(|t|-1)| = ρ+δ) : t*t*Q x + t*L x + c = 0 := by
    have hm : t • x ∈ frontier (doubleTube h d f ρ δ) :=
      (double_boundary hp hρ hs _).mpr (by rw [show x = _ from rfl, double_axis,ht]; ring)
    rw [heq, Set.mem_setOf,QuadraticMap.map_smul,map_smul,smul_eq_mul] at hm
    exact hm
  let a := ρ+δ
  have ha : 0 < a := by unfold a; linarith
  have h₁ := had (1+a) (by rw [abs_of_pos (by linarith : 0 < 1+a),add_sub_cancel_left,abs_of_pos ha])
  have h₂ := had (-(1+a)) (by rw [abs_neg,abs_of_pos (by linarith : 0 < 1+a),
    add_sub_cancel_left,abs_of_pos ha])
  have h₃ := had (1-a) (by rw [abs_of_pos (by linarith : 0 < 1-a),sub_right_comm,
    sub_self,zero_sub,abs_neg,abs_of_pos ha])
  have h₄ := had (-(1-a)) (by rw [abs_neg,abs_of_pos (by linarith : 0 < 1-a),sub_right_comm,
    sub_self,zero_sub,abs_neg,abs_of_pos ha])
  have hx : a*Q x = 0 := by linear_combination (h₁+h₂-h₃-h₄)/8
  have hq := (mul_eq_zero.mp hx).resolve_left ha.ne'
  rw [hq] at h₁ h₂
  have hc : c = 0 := by linarith
  have hz : (0 : Ambient h d f) ∈ frontier (doubleTube h d f ρ δ) := by simp [heq,hc]
  have hb := (double_boundary hp hρ hs _).mp hz
  simp [doubleFn,lastOffset,middle,axisRadius,sqA] at hb
  nlinarith

#print axioms double_not_quadric


structure DoubleGeometry (h d f : ℕ) (ρ δ : ℝ) : Prop where
  compact : IsCompact (doubleTube h d f ρ δ)
  interior_nonempty : (interior (doubleTube h d f ρ δ)).Nonempty
  smooth : ∀ w ∈ doubleTube h d f ρ δ, ContDiffAt ℝ ∞ (doubleFn ρ) w
  sublevel : doubleTube h d f ρ δ = {w | doubleFn ρ w ≤ δ^2}
  boundary : frontier (doubleTube h d f ρ δ) = {w | doubleFn ρ w = δ^2}
  regular : ∀ w ∈ frontier (doubleTube h d f ρ δ),
    Function.Surjective (fderiv ℝ (doubleFn ρ) w)
  not_quadric : ¬ ∃ (Q : QuadraticForm ℝ (Ambient h d f)) (L : Ambient h d f →ₗ[ℝ] ℝ) (c : ℝ),
    frontier (doubleTube h d f ρ δ) = {w | Q w + L w + c = 0}
  path : IsPathConnected (doubleTube h d f ρ δ)
  boundary_path : IsPathConnected (frontier (doubleTube h d f ρ δ))
  topology : Nonempty (Factors h d (roundBall f δ) ≃ₜ ↥(doubleTube h d f ρ δ))
  boundary_topology :
    Nonempty (Factors h d (roundSphere f δ) ≃ₜ ↥(frontier (doubleTube h d f ρ δ)))

theorem double_geometry (h d f : ℕ) (hf : 0 < f) (hp : 0 < δ) (hρ : δ < ρ) (hs : ρ+δ < 1) :
    DoubleGeometry h d f ρ δ where
  compact := double_compact h d f hp hρ hs
  interior_nonempty := double_interior h d f hp hρ
  smooth _ := double_smooth hp hρ hs
  sublevel := rfl
  boundary := Set.ext (double_boundary hp hρ hs)
  regular w hw := double_regular hp hρ hs ((double_boundary hp hρ hs w).mp hw)
  not_quadric := double_not_quadric h d f hp hρ hs
  path := double_path h d f hp hρ hs
  boundary_path := double_boundary_path h d f hf hp hρ hs
  topology := ⟨doubleHomeo h d f hp hρ hs⟩
  boundary_topology := ⟨doubleBoundaryHomeo h d f hp hρ hs⟩

#print axioms double_geometry
end Arnold1987.Iter
