import GermsControl
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The Taylor map for actual complex analytic functions, evaluated at zero.
We use the divided difference to identify coefficients. -/
set_option maxHeartbeats 850000
noncomputable section
namespace ArnoldGerms
open PowerSeries Filter Topology Finset Function

abbrev Fn := ℂ → ℂ
abbrev Anal (f : Fn) := AnalyticAt ℂ f 0
def tay (f : Fn) : S := mk fun n => ((swap dslope (0:ℂ))^[n] f) 0
def series (h : S) := FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n h)

variable {f g : Fn} {p : FormalMultilinearSeries ℂ ℂ ℂ}

theorem tay_zero (f : Fn) : constantCoeff (tay f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,tay,coeff_mk]
  rfl

theorem tay_coeff (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    coeff n (tay f) = p.coeff n := by
  rw [tay,coeff_mk]
  have h := hp.has_fpower_series_iterate_dslope_fslope n
  have he : (FormalMultilinearSeries.fslope^[n] p).coeff 0 =
      ((swap dslope (0:ℂ))^[n] f) 0 := h.coeff_zero 1
  rw [← he,FormalMultilinearSeries.coeff_iterate_fslope,zero_add]

theorem tay_of_series {h : S} (hp : HasFPowerSeriesAt f (series h) 0) :
    tay f = h := by
  ext n
  rw [tay_coeff hp,series,FormalMultilinearSeries.coeff_ofScalars]

theorem tay_one (hf : Anal f) : coeff 1 (tay f) = deriv f 0 := by
  obtain ⟨p,hp⟩ := hf
  rw [tay_coeff hp,hp.deriv]
  rfl

theorem tay_order (hf : Anal f) : analyticOrderAt f 0 = order (tay f) := by
  obtain ⟨p,hp⟩ := hf
  by_cases he : p = 0
  · have hs : tay f = 0 := by
      ext i
      rw [tay_coeff hp,he,map_zero]
      rfl
    rw [hs,order_zero]
    exact analyticOrderAt_eq_top.mpr (hp.locally_zero_iff.mpr he)
  · have h₁ : analyticOrderAt f 0 = p.order := by
      refine hp.analyticAt.analyticOrderAt_eq_natCast.mpr ⟨_,
        (hp.has_fpower_series_iterate_dslope_fslope p.order).analyticAt,
        hp.iterate_dslope_fslope_ne_zero he,hp.eq_pow_order_mul_iterate_dslope⟩
    rw [h₁]
    apply le_antisymm
    · apply PowerSeries.nat_le_order
      intro i hi
      rw [tay_coeff hp,FormalMultilinearSeries.coeff_eq_zero]
      exact FormalMultilinearSeries.apply_eq_zero_of_lt_order hi
    · apply PowerSeries.order_le
      rw [tay_coeff hp, Ne, FormalMultilinearSeries.coeff_eq_zero]
      exact FormalMultilinearSeries.apply_order_ne_zero he

theorem tay_sub (hf : Anal f) (hg : Anal g) : tay (f-g) = tay f - tay g := by
  obtain ⟨_,h₁⟩ := hf
  obtain ⟨_,h₂⟩ := hg
  ext n
  rw [map_sub,tay_coeff (h₁.sub h₂),tay_coeff h₁,tay_coeff h₂]
  rfl

theorem tay_add (hf : Anal f) (hg : Anal g) : tay (f+g) = tay f + tay g := by
  obtain ⟨_,h₁⟩ := hf
  obtain ⟨_,h₂⟩ := hg
  ext n
  rw [map_add,tay_coeff (h₁.add h₂),tay_coeff h₁,tay_coeff h₂]
  rfl

theorem tay_id : tay id = X := by
  apply tay_of_series
  rw [hasFPowerSeriesAt_iff]
  apply Eventually.of_forall
  intro z
  simp only [series, FormalMultilinearSeries.coeff_ofScalars,zero_add,id_eq]
  have h := hasSum_single (f := fun i : ℕ => z^i • coeff i (X:S)) 1
    (by intro i hi; simp [coeff_X,hi])
  simpa using h

theorem tay_const (a : ℂ) : tay (fun _ => a) = C a := by
  apply tay_of_series
  rw [hasFPowerSeriesAt_iff]
  apply Eventually.of_forall
  intro z
  simp only [series, FormalMultilinearSeries.coeff_ofScalars]
  have h := hasSum_single (f := fun i : ℕ => z^i • coeff i (C a:S)) 0
    (by intro i hi; simp [coeff_C,hi])
  simpa using h

theorem local_sum (hf : Anal f) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun i : ℕ => z^i * coeff i (tay f)) (f z) ∧
      Summable (fun i : ℕ => ‖z^i * coeff i (tay f)‖) := by
  obtain ⟨p,hp⟩ := hf
  filter_upwards [hasFPowerSeriesAt_iff.mp hp,EMetric.ball_mem_nhds (0:ℂ) hp.radius_pos]
    with z h1 h2
  constructor
  · simpa only [zero_add,smul_eq_mul,tay_coeff hp] using h1
  · simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,tay_coeff hp]
      using p.summable_norm_apply h2

theorem tay_mul (hf : Anal f) (hg : Anal g) : tay (f*g) = tay f * tay g := by
  apply tay_of_series
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [local_sum hf,local_sum hg] with z h k
  have hc := hasSum_sum_range_mul_of_summable_norm h.2 k.2
  rw [h.1.tsum_eq,k.1.tsum_eq] at hc
  simp only [zero_add,Pi.mul_apply,series,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul]
  convert hc using 1
  funext n
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (tay f) * coeff j (tay g)),mul_sum]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : z ^ n = z ^ i * z ^ (n-i) := by rw [← pow_add,Nat.add_sub_of_le hle]
  rw [he]
  ring

#print axioms tay_mul
#print axioms tay_order
end ArnoldGerms
