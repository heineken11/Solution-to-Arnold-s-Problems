import GeneralTubeLayer

/-! Exact signed polynomial cap formula for all odd first block dimensions at
least three, and every even transverse dimension. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {h d : ℕ}

theorem tubeAll_compact (h d : ℕ) {e : ℝ} (he : 0 < e) : IsCompact (tubeAll h d e) := by
  apply compact_of_box (1+e)
  · unfold tubeAll
    exact isClosed_le (by fun_prop) continuous_const
  · intro w hw
    change (Real.sqrt (w.1.1^2+‖w.1.2‖^2)-1)^2 + ‖w.2‖^2 ≤ e^2 at hw
    have hr := bound2 (Real.sqrt (w.1.1^2+‖w.1.2‖^2)-1) e he.le
      (by linarith [sq_nonneg ‖w.2‖])
    have hy : ‖w.2‖ ≤ e :=
      le_of_sq_le_sq (by linarith [sq_nonneg (Real.sqrt (w.1.1^2+‖w.1.2‖^2)-1)]) he.le
    rw [Prod.norm_def]
    exact max_le (radial_norm_bound w.1 _ (by linarith) (by linarith [(abs_le.mp hr).2]))
      (by linarith)

theorem rotateAll (p : ℝ) (q : Transverse d) (m : ℝ) (hm : 0 < m)
    (hm2 : m^2=p^2+‖q‖^2) (f : ℝ → ℝ → ℝ) :
    (∫ x : ℝ × Transverse d, f (x.1^2+‖x.2‖^2) (p*x.1+⟪q,x.2⟫)) =
    ∫ x : ℝ × Transverse d, f (x.1^2+‖x.2‖^2) (m*x.1) := by
  let a := p/m
  let b := m⁻¹ • q
  have hu : a^2+‖b‖^2=1 := by
    unfold a b
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_pow]
    field_simp
    linarith
  rw [integral_reflectD a b hu (fun x => f (x.1^2+‖x.2‖^2) (p*x.1+⟪q,x.2⟫))]
  apply integral_congr_ae
  filter_upwards with w
  have hdot (v : ℝ) (z : Transverse d) : p*v+⟪q,z⟫ = m*(a*v+⟪b,z⟫) := by
    unfold a b
    rw [real_inner_smul_left]
    field_simp
  simp only [reflect_square a b hu, hdot, reflect_first a b hu]

private theorem volume_to_fiberAll {e : ℝ} (he : 0 < e) (p : ℝ)
    (q : Transverse (h+1)) (b : Transverse d) (c : ℝ) (hw : 0 < normAll p q b)
    (ha : 0 < aAll p q b) :
    cutAll e p q b c =
    ∫ y : Transverse d, ∫ x, fiberAll h e (aAll p q b)
      (c/normAll p q b + ⟪bAll p q b,y⟫) (‖y‖^2) x := by
  let S := tubeAll h d e ∩ {w | p*w.1.1 + ⟪q,w.1.2⟫ + ⟪b,w.2⟫ ≤ c}
  have hk : IsCompact S := (tubeAll_compact h d he).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have hi : Integrable (S.indicator (1 : XY h d → ℝ)) :=
    (continuous_const.continuousOn.integrableOn_compact hk).integrable_indicator hk.measurableSet
  change volume.real S = _
  rw [← integral_indicator_one hk.measurableSet, Measure.volume_eq_prod (ℝ × Transverse (h+1))
    (Transverse d), integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  let m := Real.sqrt (p^2+‖q‖^2)
  have hm : 0 < m := by
    unfold aAll at ha
    exact (div_pos_iff_of_pos_right hw).mp ha
  let f (s l : ℝ) := if (Real.sqrt s-1)^2+‖y‖^2 ≤ e^2 ∧ l+⟪b,y⟫ ≤ c then (1:ℝ) else 0
  refine Eq.trans ?_ ((rotateAll p q m hm (Real.sq_sqrt (by positivity)) f).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    simp only [f, S, Set.indicator, tubeAll, mem_inter_iff, mem_setOf_eq, Pi.one_apply]
  · apply integral_congr_ae
    filter_upwards with x
    have hh : m*x.1 + ⟪b,y⟫ ≤ c ↔
        aAll p q b*x.1 ≤ c/normAll p q b+⟪bAll p q b,y⟫ := by
      unfold bAll
      change _ ↔ m/normAll p q b*x.1 ≤ _
      rw [real_inner_smul_left]
      field_simp
      constructor <;> intro hx <;> linarith
    simp only [fiberAll, f, hh]

theorem volume_reductionAll {e : ℝ} (he : 0 < e) (he1 : e < 1) (p : ℝ)
    (q : Transverse (h+1)) (b : Transverse d) (c : ℝ) (hw : 0 < normAll p q b)
    (ha : 0 < aAll p q b) :
    aAll p q b ^ (2*h+1) * cutAll e p q b c =
      reducedAll h e (aAll p q b) (c/normAll p q b) (bAll p q b) := by
  let a := aAll p q b
  let b' := bAll p q b
  let t := c/normAll p q b
  have hu : a^2+‖b'‖^2=1 := unitAll p q b hw
  have hu' : (-a)^2+‖b'‖^2=1 := by rwa [neg_sq]
  have h₁ := wtAll_integrable h he a t b'
  have h₂ := wtAll_integrable h he (-a) t b'
  let g (w : ℝ × Transverse d) :=
    radialFactor h * (wtAll h e a t b' w - wtAll h e (-a) t b' w)
  have hg : Integrable g := (h₁.sub h₂).const_mul _
  rw [volume_to_fiberAll he p q b c hw ha, ← integral_const_mul]
  calc
    _ = ∫ y : Transverse d, ∫ w : ℝ, g (w,y) :=
      integral_congr_ae (Filter.Eventually.of_forall (fiber_to_weightAll h he he1 ha b' t))
    _ = ∫ w : ℝ × Transverse d, g w := (integral_prod_symm g hg).symm
    _ = reducedAll h e a t b' := by
      unfold g reducedAll
      rw [integral_const_mul, integral_sub h₁ h₂, wtAll_tilt h e a t b' hu,
        wtAll_tilt h e (-a) t b' hu']

theorem upper_reductionAll {e : ℝ} (he : 0 < e) (he1 : e < 1) (p : ℝ)
    (q : Transverse (h+1)) (b : Transverse d) (c : ℝ) (hw : 0 < normAll p q b)
    (ha : 0 < aAll p q b) :
    aAll p q b ^ (2*h+1) * upperAll e p q b c =
      reducedAll h e (aAll p q b) (-c/normAll p q b) (-(bAll p q b)) := by
  have hu : upperAll e p q b c = cutAll e (-p) (-q) (-b) (-c) := by
    unfold upperAll cutAll
    congr 1
    ext w
    simp only [mem_inter_iff, mem_setOf_eq, neg_mul, inner_neg_left, ← neg_add, neg_le_neg_iff]
  rw [hu]
  simpa only [aAll, bAll, normAll, neg_sq, norm_neg, smul_neg] using
    volume_reductionAll he he1 (-p) (-q) (-b) (-c)
      (by simpa only [normAll, neg_sq, norm_neg] using hw)
      (by simpa only [aAll, normAll, neg_sq, norm_neg] using ha)

#print axioms volume_reductionAll
#print axioms upper_reductionAll
end Arnold1987
