import DiskCancel

/-! Identification of the fixed Taylor coefficients on the affine slice
and of the first new coefficient in the time perturbation. -/
noncomputable section
namespace ArnoldGerms.Disk
open Filter Topology Metric Function
variable {r n : ℕ} {t : ℂ}

/-- The coefficient of the first possibly nonzero term is the limit of
the corresponding quotient, including when that limit vanishes. -/
theorem leading_of_tendsto {f : Fn} (hf : Anal f)
    (ht : Tendsto (fun z => f z / z^n) (𝓝[≠] 0) (𝓝 t)) :
    PowerSeries.coeff n (tay f) = t := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero,div_one] at ht
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,tay_zero]
    exact tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds hf.continuousAt) ht
  | succ n ih =>
    have hpow : Tendsto (fun z : ℂ => z^(n+1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_pow (Nat.succ_ne_zero n),id_eq] using
        (tendsto_nhdsWithin_of_tendsto_nhds ((continuousAt_id (x := (0:ℂ))).pow (n+1))
          (s := ({0}ᶜ : Set ℂ)))
    have hh : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
      have hh := ht.mul hpow
      rw [mul_zero] at hh
      apply hh.congr'
      filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact div_mul_cancel₀ _ (pow_ne_zero _ hz)
    have h0 := tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds hf.continuousAt) hh
    have hg : Anal (dslope f 0) := by
      obtain ⟨p,hp⟩ := hf
      exact (hp.has_fpower_series_iterate_dslope_fslope 1).analyticAt
    have hl : Tendsto (fun z => dslope f 0 z / z^n) (𝓝[≠] 0) (𝓝 t) := by
      apply ht.congr'
      filter_upwards [eventually_mem_nhdsWithin] with z hz
      rw [dslope_of_ne _ hz,slope_def_field,h0,sub_zero,sub_zero,pow_succ']
      simp only [div_eq_mul_inv,mul_inv,mul_assoc]
    have hc := ih hg hl
    rw [tay,PowerSeries.coeff_mk,iterate_succ_apply]
    rw [tay,PowerSeries.coeff_mk] at hc
    exact hc

theorem V_same {F G : D} (h : F-G ∈ V r) : Same (r+1) (tay F.coe) (tay G.coe) := by
  intro i hi
  suffices hh : coeff i (F-G) = 0 by
    rw [map_sub,sub_eq_zero] at hh
    rw [coeff_tay,coeff_tay,hh]
  rw [← coeff_tay]
  apply leading_of_tendsto (analytic (F-G) (by simp))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun z : ℂ => ‖F-G‖ * ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ => ‖F-G‖ * ‖z‖) 0 :=
      continuousAt_const.mul continuous_norm.continuousAt
    simpa only [norm_zero,mul_zero] using tendsto_nhdsWithin_of_tendsto_nhds hc
      (s := ({0}ᶜ : Set ℂ))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds
    (closedBall_mem_nhds (0:ℂ) one_pos)] with z hz hz'
  have hn : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz'
  rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) _)]
  rw [mul_assoc, ← pow_succ']
  exact (norm_eval_le h hz').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) hn (by omega)) (norm_nonneg _))

theorem tay_Z : tay Z.coe = PowerSeries.X := by
  have hz : Z.coe =ᶠ[𝓝 0] id := by
    filter_upwards [closedBall_mem_nhds (0:ℂ) one_pos] with z h
    exact coe_Z (by simpa [mem_closedBall] using h)
  obtain ⟨p,hp⟩ := (analyticAt_id : Anal id)
  rw [← tay_id]
  apply PowerSeries.ext
  intro i
  rw [tay_coeff (hp.congr hz.symm), tay_coeff hp]

theorem perturbation_coeff (hr : r ≠ 0) (ht : ‖(r:ℂ)*t‖ < 1) :
    coeff (r+1) (perturbation r t) = t := by
  have hh : Tendsto (fun z => (perturbation r t - Z).coe z / z^(r+1))
      (𝓝[≠] 0) (𝓝 t) := by
    apply (Flow.leading_correction hr t).congr'
    filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds (0:ℂ) one_pos)] with z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    rw [coe_sub,perturbation_apply ht hz',coe_Z hz']
  have hl := leading_of_tendsto (analytic (perturbation r t-Z) (by simp)) hh
  rw [coeff_tay,map_sub,← coeff_tay Z,tay_Z,PowerSeries.coeff_X,if_neg (by omega),sub_zero] at hl
  exact hl

#print axioms V_same
#print axioms perturbation_coeff
end ArnoldGerms.Disk
