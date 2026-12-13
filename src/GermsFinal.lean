import GermsApprox

/-! Transfer of all fixed point multiplicities to the limit of the actual
disk-algebra approximants. The change of scale is the same at every stage. -/
noncomputable section
namespace ArnoldGerms.Approx.Stages
open PowerSeries Filter Topology Ordinary
open Controlled
set_option maxHeartbeats 850000

lemma tay_scaled {f g : Fn} (hf : Anal f) (hg : Anal g)
    (he : ∀ᶠ z in 𝓝 0, f z = 32 * g ((32:ℂ)⁻¹ * z)) :
    tay f = (32:ℂ) • comp (tay g) ((32:ℂ)⁻¹ • X) := by
  let m := fun z : ℂ => (32:ℂ)⁻¹ * z
  have hm : Anal m := analyticAt_const.mul analyticAt_id
  have hz : m 0 = 0 := mul_zero _
  have hgm : Anal (g ∘ m) := (show AnalyticAt ℂ g (m 0) by rw [hz]; exact hg).comp hm
  have hp : Anal ((fun _ => (32:ℂ)) * (g ∘ m)) := analyticAt_const.mul hgm
  rw [(germ_eq hf hp).mp he,tay_mul analyticAt_const hgm,tay_const,tay_comp hg hm hz]
  rw [show tay m = _ from linear_tay (32:ℂ)⁻¹,PowerSeries.smul_eq_C_mul _ 32]

lemma scaled_order {f g : S} (he : f = (32:ℂ) • comp g ((32:ℂ)⁻¹ • X)) :
    order (f-X) = order (g-X) := by
  have hh (i : ℕ) : coeff i (f-X) = 0 ↔ coeff i (g-X) = 0 := by
    rw [he,map_sub,map_sub,coeff_smul,smul_eq_mul,coeff_scale_subst,coeff_X]
    split
    · next hi => subst i; norm_num; ring_nf
    · simp
  exact le_antisymm (le_order _ _ fun i hi => (hh i).mp (coeff_of_lt_order i hi))
    (le_order _ _ fun i hi => (hh i).mpr (coeff_of_lt_order i hi))

variable (A : ℕ → ℝ)
def raw : Fn := (series (Controlled.limit A)).sum
def output : Bool → Fn := letters (finalMap A).coe

lemma raw_spec : Anal (raw A) ∧ raw A 0 = 0 ∧ tay (raw A) = Controlled.limit A := by
  let p := series (Controlled.limit A)
  have he : (1:ENNReal) ≤ p.radius := by
    have hc (n : ℕ) : ‖coeff n (Controlled.limit A)‖ ≤ 2 :=
      (Finset.single_le_sum (f := fun i => ‖coeff i (Controlled.limit A)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
        (limit_bound A _)
    have hr := p.le_radius_of_bound 2 (r := 1) (fun n => by
      simpa only [p,series,FormalMultilinearSeries.ofScalars_norm,NNReal.coe_one,one_pow,mul_one]
        using hc n)
    rwa [ENNReal.coe_one] at hr
  have hp : HasFPowerSeriesAt (raw A) (series (Controlled.limit A)) 0 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos he)).hasFPowerSeriesAt
  have ht := tay_of_series hp
  refine ⟨hp.analyticAt, ?_,ht⟩
  rw [← tay_zero (raw A),ht]
  exact (Controlled.limit_tang A).1

lemma final_spec : Anal (finalMap A).coe ∧ (finalMap A).coe 0 = 0 ∧ Tang (tay (finalMap A).coe) := by
  have ha : Anal (finalMap A).coe := Disk.analytic _ (by simp)
  have he : ∀ᶠ z in 𝓝 0, (finalMap A).coe z = 32 * raw A (32⁻¹ * z) := by
    filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) one_pos] with z hz
    exact lift_apply (limit_bound A) (by simpa [Metric.mem_closedBall] using hz)
  have hz : (finalMap A).coe 0 = 0 := by
    simpa [(raw_spec A).2.1] using he.self_of_nhds
  refine ⟨ha,hz,by rw [Fix,tay_zero,hz],?_⟩
  rw [tay_scaled ha (raw_spec A).1 he,(raw_spec A).2.2,coeff_smul,
    coeff_scale_subst,(Controlled.limit_tang A).2]
  norm_num

lemma output_good (a : Bool) : Anal (output A a) ∧ output A a 0 = 0 ∧
    deriv (output A a) 0 ≠ 0 ∧ LocalInverse (output A a) := by
  obtain ⟨ha,hz,ht⟩ := final_spec A
  obtain ⟨hf,hf0⟩ := good_generators ha hz a
  have hd : deriv (output A a) 0 ≠ 0 := by
    rw [output,← tay_one hf]
    have hm : tay (letters (finalMap A).coe a) = generators (tay (finalMap A).coe) a :=
      congrFun (letter_series ha) a
    rw [hm]
    exact generator_linear ht a
  exact ⟨hf,hf0,hd,local_inverse hf hf0 hd⟩

lemma output_order (w : Word) :
    Anal (wordFun (output A) w) ∧ wordFun (output A) w 0 = 0 ∧
    analyticOrderAt (wordFun (output A) w - id) 0 = order (run (Controlled.limit A) w - X) := by
  obtain ⟨ha,hz,ht⟩ := raw_spec A
  obtain ⟨hg,_,hm⟩ := bridge (good_generators ha hz) w
  obtain ⟨hf,hf0,_⟩ := bridge (good_generators (final_spec A).1 (final_spec A).2.1) w
  rw [letter_series ha,ht] at hm
  refine ⟨hf,hf0,?_⟩
  rw [output,tay_order (hf.sub analyticAt_id),tay_sub hf analyticAt_id,tay_id]
  have he := tay_scaled hf hg (conjugacy (limit_bound A) hz w)
  rw [hm] at he
  exact scaled_order he

theorem selected (j : ℕ) :
    analyticOrderNatAt (W (finalMap A).coe (Controlled.seq A j).t - id) 0 =
      (Controlled.seq A (j+1)).d + 1 := by
  change analyticOrderNatAt (wordFun (output A) (word (Controlled.seq A j).t) - id) 0 = _
  rw [analyticOrderNatAt,(output_order A _).2.2]
  exact Controlled.selected_order A j

theorem disk_limit_growth (hA : ∀ n, 0 ≤ A n) :
    (∀ a, Anal (output A a) ∧ output A a 0 = 0 ∧
      deriv (output A a) 0 ≠ 0 ∧ LocalInverse (output A a)) ∧
    (∀ w : Word, w ≠ [] → analyticOrderAt (wordFun (output A) w - id) 0 < ⊤) ∧
    StrictMono (fun j => (Controlled.seq A j).len) ∧
    Tendsto (fun j => (maxAnalytic (output A) (Controlled.seq A j).len : ℝ) /
      (1 + A (Controlled.seq A j).len)) atTop atTop := by
  refine ⟨output_good A,?_,Controlled.increase_len A,?_⟩
  · intro w hw
    rw [(output_order A w).2.2]
    exact Controlled.finite_order A w hw
  apply tendsto_atTop.mpr
  intro p
  obtain ⟨n,hn⟩ := exists_nat_gt p
  apply eventually_atTop.mpr
  refine ⟨n, ?_⟩
  intro j hj
  have hpos : 0 < 1 + A (Controlled.seq A j).len := add_pos_of_pos_of_nonneg one_pos (hA _)
  have he : (Controlled.seq A (j+1)).d + 1 ≤ maxAnalytic (output A) (Controlled.seq A j).len := by
    rw [← selected A j]
    exact Finset.le_sup (f := fun w => analyticOrderNatAt (wordFun (output A) w - id) 0)
      ((List.finite_length_eq Bool (Controlled.seq A j).len).mem_toFinset.mpr
        (show (word (Controlled.seq A j).t).length = (Controlled.seq A j).len from rfl))
  have bound : ((j:ℝ)+1) < maxAnalytic (output A) (Controlled.seq A j).len /
      (1 + A (Controlled.seq A j).len) :=
    (lt_div_iff₀ hpos).mpr ((Controlled.step A j).bound.trans_le (Nat.cast_le.mpr
      ((Nat.le_succ _).trans he)))
  exact le_trans (show p ≤ (j:ℝ) + 1 by
    have hh : (n:ℝ) ≤ j := Nat.cast_le.mpr hj
    linarith) bound.le

#print axioms selected
#print axioms disk_limit_growth
end ArnoldGerms.Approx.Stages
