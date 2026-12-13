import GermsAnalytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exact analytic cancellation for the monomial flow
Use the complex power analytic near one. The flow law follows by taking
d-th powers of the unit factors, then using local injectivity at one.
-/
noncomputable section
namespace ArnoldGerms.Flow
open Filter Topology
set_option maxHeartbeats 650000

def base (d : ℕ) (t z : ℂ) := 1 - (d:ℂ)*t*z^d
def unitFactor (d : ℕ) (t z : ℂ) := base d t z ^ (-(d:ℂ)⁻¹)
def P (d : ℕ) (t z : ℂ) := z * unitFactor d t z

variable {d : ℕ}

theorem base_zero (hd : d ≠ 0) (t : ℂ) : base d t 0 = 1 := by
  simp [base,zero_pow hd]

theorem unit_zero (hd : d ≠ 0) (t : ℂ) : unitFactor d t 0 = 1 := by
  rw [unitFactor,base_zero hd,Complex.one_cpow]

theorem unit_analytic (hd : d ≠ 0) (t : ℂ) : Anal (unitFactor d t) := by
  have ha : Anal (base d t) := analyticAt_const.sub
    (analyticAt_const.mul (analyticAt_id.pow d))
  apply ha.cpow analyticAt_const
  rw [base_zero hd]
  exact Complex.one_mem_slitPlane

theorem analytic (hd : d ≠ 0) (t : ℂ) : Anal (P d t) :=
  analyticAt_id.mul (unit_analytic hd t)

theorem tends_zero (hd : d ≠ 0) (t : ℂ) : Tendsto (P d t) (𝓝 0) (𝓝 0) := by
  simpa [ContinuousAt,P] using (analytic hd t).continuousAt

theorem unit_pow (hd : d ≠ 0) (t z : ℂ) : unitFactor d t z ^ d = (base d t z)⁻¹ := by
  rw [unitFactor,Complex.cpow_neg,inv_pow,Complex.cpow_nat_inv_pow _ hd]

theorem power_near_one (hd : d ≠ 0) {f g : Fn} (hf : Tendsto f (𝓝 0) (𝓝 1))
    (hg : Tendsto g (𝓝 0) (𝓝 1)) (h : ∀ᶠ z in 𝓝 0, f z ^ d = g z ^ d) :
    ∀ᶠ z in 𝓝 0, f z = g z := by
  have hs : HasStrictDerivAt (fun z : ℂ => z^d) (d:ℂ) 1 := by
    simpa using (hasStrictDerivAt_id (1:ℂ)).pow d
  have he := (hs.hasStrictFDerivAt_equiv (Nat.cast_ne_zero.mpr hd)).eventually_left_inverse
  filter_upwards [hf.eventually he,hg.eventually he,h] with z hx hy hz
  exact hx.symm.trans ((congrArg _ hz).trans hy)

theorem unit_add (hd : d ≠ 0) (s t : ℂ) :
    ∀ᶠ z in 𝓝 0, unitFactor d s z * unitFactor d t (P d s z) = unitFactor d (s+t) z := by
  have hu : ∀ a, Tendsto (unitFactor d a) (𝓝 0) (𝓝 1) := by
    intro a
    simpa only [ContinuousAt,unit_zero hd] using (unit_analytic hd a).continuousAt
  have h := (hu s).mul ((hu t).comp (tends_zero hd s))
  rw [one_mul] at h
  apply power_near_one hd h (hu (s+t))
  have hb : ContinuousAt (base d s) 0 := by unfold base; fun_prop
  filter_upwards [hb.eventually_ne (by rw [base_zero hd]; exact one_ne_zero)] with z hz
  change (unitFactor d s z * unitFactor d t (P d s z))^d = _
  rw [mul_pow,unit_pow hd,unit_pow hd,unit_pow hd,← mul_inv]
  congr 1
  change base d s z * (1-(d:ℂ)*t*(P d s z)^d) = base d (s+t) z
  rw [P,mul_pow,unit_pow hd]
  field_simp
  unfold base
  ring

theorem compose (hd : d ≠ 0) (s t : ℂ) :
    ∀ᶠ z in 𝓝 0, P d t (P d s z) = P d (s+t) z := by
  filter_upwards [unit_add hd s t] with z hz
  change z * unitFactor d s z * unitFactor d t (P d s z) = z * unitFactor d (s+t) z
  rw [mul_assoc,hz]

theorem iterate (hd : d ≠ 0) (s t : ℂ) (k : ℕ) :
    ∀ᶠ z in 𝓝 0, (P d t)^[k] (P d s z) = P d (s+k*t) z := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih,compose hd (s+k*t) t] with z hz hc
    rw [Function.iterate_succ_apply',hz,hc]
    push_cast
    ring_nf

def conjugate (f : Fn) (z : ℂ) := b * f (b⁻¹ * z)
def psi (d : ℕ) (f : Fn) (z : ℂ) := (conjugate f)^[2^d] (f z)

theorem conjugate_P (hd : Odd d) (t : ℂ) :
    conjugate (P d t) = P d (-t / 2^d) := by
  ext z : 1
  have he : base d t (b⁻¹*z) = base d (-t / 2^d) z := by
    rw [base,base,mul_pow,inv_pow,b,hd.neg_pow]
    ring
  rw [conjugate,P,P,unitFactor,he,← mul_assoc,← mul_assoc,mul_inv_cancel₀ b0,one_mul]
  rfl

theorem cancellation (hd : Odd d) (t : ℂ) :
    ∀ᶠ z in 𝓝 0, psi d (P d t) z = z := by
  have ht : t + (↑((2:ℕ)^d):ℂ) * (-t / 2^d) = 0 := by
    push_cast
    field_simp
    ring
  filter_upwards [iterate (show d ≠ 0 by obtain ⟨k,hk⟩ := hd; omega) t (-t / 2^d) (2^d)] with z hz
  rw [psi,conjugate_P hd,hz,ht]
  simp [P,unitFactor,base]

theorem leading_correction (hd : d ≠ 0) (t : ℂ) :
    Tendsto (fun z => (P d t z - z) / z^(d+1)) (𝓝[≠] 0) (𝓝 t) := by
  have h0 : (1:ℂ) - (d:ℂ)*t*0 ∈ Complex.slitPlane := by
    simp
  have hf : HasDerivAt (fun x : ℂ => 1 - (d:ℂ)*t*x) (-((d:ℂ)*t)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).const_mul ((d:ℂ)*t)).const_sub 1)
  have he : HasDerivAt (fun x : ℂ => (1 - (d:ℂ)*t*x)^(-(d:ℂ)⁻¹)) t 0 := by
    convert hf.cpow_const (c := -(d:ℂ)⁻¹) h0 using 1
    have hc : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    simp
    field_simp
  have hp : Tendsto (fun z : ℂ => z^d) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [id_eq,zero_pow hd] using
        (tendsto_nhdsWithin_of_tendsto_nhds ((continuousAt_id (x := (0:ℂ))).pow d) (s := ({0}ᶜ : Set ℂ)))
    · exact eventually_mem_nhdsWithin.mono fun z hz => pow_ne_zero d hz
  apply ((hasDerivAt_iff_tendsto_slope.mp he).comp hp).congr'
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  have h : z ≠ 0 := hz
  rw [Function.comp_apply,slope_def_field]
  simp only [mul_zero,sub_zero,Complex.one_cpow,P,unitFactor,base,pow_succ]
  field_simp

theorem time_derivative (hd : d ≠ 0) (t : ℂ) :
    ∀ᶠ z in 𝓝 0, HasDerivAt (fun s => P d s z) (P d t z ^ (d+1)) t := by
  have hs : ∀ᶠ z in 𝓝 0, base d t z ∈ Complex.slitPlane := by
    have hc : ContinuousAt (base d t) 0 := by unfold base; fun_prop
    exact hc.eventually (Complex.isOpen_slitPlane.eventually_mem
      (by rw [base_zero hd]; exact Complex.one_mem_slitPlane))
  filter_upwards [hs] with z hz
  have hb : HasDerivAt (fun s => base d s z) (-((d:ℂ)*z^d)) t := by
    simpa [base] using ((((hasDerivAt_id' t).const_mul (d:ℂ)).mul_const (z^d)).const_sub 1)
  have he := (hb.cpow_const (c := -(d:ℂ)⁻¹) hz).const_mul z
  have hc : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hn := Complex.slitPlane_ne_zero hz
  convert he using 1
  rw [P,pow_succ,mul_pow,unit_pow hd,unitFactor,Complex.cpow_sub _ _ hn,Complex.cpow_one]
  field_simp

#print axioms analytic
#print axioms compose
#print axioms cancellation
#print axioms leading_correction
#print axioms time_derivative
end ArnoldGerms.Flow
