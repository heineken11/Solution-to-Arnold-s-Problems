import GeneralTubeCap

/-! Exact reduction for every hyperplane with nonzero first block, in every
ambient dimension 3+2d. The constant K is the volume of the transverse unit ball. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {d : ℕ}

theorem tube_compactD (d : ℕ) {e : ℝ} (he : 0 < e) : IsCompact (tubeD d e) := by
  apply compact_of_box (1+e)
  · unfold tubeD sq3
    exact isClosed_le (by fun_prop) continuous_const
  · intro w hw
    change (Real.sqrt (sq3 w.1)-1)^2 + ‖w.2‖^2 ≤ e^2 at hw
    have hr := bound2 (Real.sqrt (sq3 w.1) - 1) e he.le
      (by linarith [sq_nonneg ‖w.2‖])
    have hx : Real.sqrt (sq3 w.1) ≤ 1 + e := by linarith [(abs_le.mp hr).2]
    have hy : ‖w.2‖ ≤ e :=
      le_of_sq_le_sq (by linarith [sq_nonneg (Real.sqrt (sq3 w.1)-1)]) he.le
    rw [Prod.norm_def]
    refine max_le (sq3_le_norm _ _ (by linarith) ?_) (by linarith)
    rw [← Real.sq_sqrt (s3_pos w.1)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2

private lemma fiber_to_weightD {e a : ℝ} (he : 0 < e) (he1 : e < 1) (ha : 0 < a)
    (b : Transverse d) (t : ℝ) (y : Transverse d) :
    (∫ x : D3, fiber e a (t+⟪b,y⟫) (‖y‖^2) x) =
    ∫ w : ℝ, 2*Real.pi/a * (weightD e a b t (w,y) - weightD e (-a) b t (w,y)) := by
  have hh := fiber_to_weight he he1 ha 0 (t+⟪b,y⟫) (0, ‖y‖)
  simp only [sq2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, zero_mul, add_zero] at hh
  refine hh.trans ?_
  apply integral_congr_ae
  filter_upwards with w
  simp only [weight, weightD, sq3, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, zero_mul]
  rw [add_right_comm t ⟪b,y⟫ (a*(1+w)), add_right_comm t ⟪b,y⟫ (-a*(1+w))]

private theorem volume_to_fiberD {e : ℝ} (he : 0 < e) (p q r : ℝ)
    (b : Transverse d) (c : ℝ) (N : ℝ) (hN : 0 < N) :
    cutVolumeD d e p q r b c =
    ∫ y : Transverse d, ∫ x : D3, fiber e (Real.sqrt (p^2+q^2+r^2)/N)
      (c/N + ⟪(-N⁻¹) • b,y⟫) (‖y‖^2) x := by
  let S := tubeD d e ∩ {w | p*w.1.1 + q*w.1.2.1 + r*w.1.2.2 + ⟪b,w.2⟫ ≤ c}
  have hk : IsCompact S := (tube_compactD d he).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have hi : Integrable (S.indicator (1 : (D3 × Transverse d) → ℝ)) :=
    (continuous_const.continuousOn.integrableOn_compact hk).integrable_indicator hk.measurableSet
  change volume.real S = _
  rw [← integral_indicator_one hk.measurableSet, Measure.volume_eq_prod D3 (Transverse d),
    integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  let f (s l : ℝ) := if (Real.sqrt s-1)^2+‖y‖^2 ≤ e^2 ∧ l+⟪b,y⟫ ≤ c then (1:ℝ) else 0
  refine Eq.trans ?_ ((rotate3 p q r f).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    simp only [f, S, Set.indicator, tubeD, mem_inter_iff, mem_setOf_eq, sq3, Pi.one_apply]
  · apply integral_congr_ae
    filter_upwards with x
    have hh : Real.sqrt (p^2+q^2+r^2)*x.1 + ⟪b,y⟫ ≤ c ↔
        Real.sqrt (p^2+q^2+r^2)/N*x.1 ≤ c/N+⟪(-N⁻¹) • b,y⟫ := by
      rw [real_inner_smul_left]
      field_simp
      constructor <;> intro hx <;> linarith
    simp only [fiber, f, sq3, hh]

theorem volume_reductionD {d : ℕ} (hd : 0 < d) {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (p q r : ℝ) (b : Transverse d) (c : ℝ) (hw : 0 < p^2+q^2+r^2+‖b‖^2)
    (ha : 0 < Real.sqrt (p^2+q^2+r^2) / Real.sqrt (p^2+q^2+r^2+‖b‖^2)) :
    cutVolumeD d e p q r b c = reducedD d (unitBallD d) e
      (Real.sqrt (p^2+q^2+r^2) / Real.sqrt (p^2+q^2+r^2+‖b‖^2))
      (c / Real.sqrt (p^2+q^2+r^2+‖b‖^2)) := by
  let N := Real.sqrt (p^2+q^2+r^2+‖b‖^2)
  have hN : 0 < N := Real.sqrt_pos.mpr hw
  have hN2 : N^2 = p^2+q^2+r^2+‖b‖^2 := Real.sq_sqrt hw.le
  let a := Real.sqrt (p^2+q^2+r^2)/N
  let b' := (-N⁻¹) • b
  let t := c/N
  have hu : a^2+‖b'‖^2=1 := by
    unfold a b'
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, inv_pow, div_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  have hu' : (-a)^2+‖b'‖^2=1 := by rwa [neg_sq]
  have h₁ := weight_integrableD he a b' t
  have h₂ := weight_integrableD he (-a) b' t
  let g (w : ℝ × Transverse d) :=
    2*Real.pi/a * (weightD e a b' t w - weightD e (-a) b' t w)
  have hg : Integrable g := (h₁.sub h₂).const_mul _
  calc
    _ = ∫ y : Transverse d, ∫ x : D3, fiber e a (t+⟪b',y⟫) (‖y‖^2) x :=
      volume_to_fiberD he p q r b c N hN
    _ = ∫ y : Transverse d, ∫ w : ℝ, g (w,y) :=
      integral_congr_ae (Filter.Eventually.of_forall (fiber_to_weightD he he1 ha b' t))
    _ = ∫ w : ℝ × Transverse d, g w := (integral_prod_symm g hg).symm
    _ = reducedD d (unitBallD d) e a t := by
      unfold g reducedD
      rw [integral_const_mul, integral_sub h₁ h₂, weight_capD hd he a b' t hu,
        weight_capD hd he (-a) b' t hu']
      ring

theorem upper_reductionD {d : ℕ} (hd : 0 < d) {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (p q r : ℝ) (b : Transverse d) (c : ℝ) (hw : 0 < p^2+q^2+r^2+‖b‖^2)
    (ha : 0 < Real.sqrt (p^2+q^2+r^2) / Real.sqrt (p^2+q^2+r^2+‖b‖^2)) :
    upperVolumeD d e p q r b c = reducedD d (unitBallD d) e
      (Real.sqrt (p^2+q^2+r^2) / Real.sqrt (p^2+q^2+r^2+‖b‖^2))
      (-c / Real.sqrt (p^2+q^2+r^2+‖b‖^2)) := by
  have hu : upperVolumeD d e p q r b c = cutVolumeD d e (-p) (-q) (-r) (-b) (-c) := by
    unfold upperVolumeD cutVolumeD
    congr 1
    ext w
    simp only [mem_inter_iff, mem_setOf_eq, neg_mul, inner_neg_left, ← neg_add, neg_le_neg_iff]
  rw [hu]
  simpa only [neg_sq, norm_neg] using volume_reductionD hd he he1 (-p) (-q) (-r) (-b) (-c)
    (by simpa only [neg_sq, norm_neg] using hw) (by simpa only [neg_sq, norm_neg] using ha)

#print axioms volume_reductionD
#print axioms upper_reductionD
end Arnold1987
