import IterBase
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Spherical averaging of homogeneous weights followed by radial slicing.
The factorization of products for Bochner integrals works even when no
boundedness condition has been imposed on the radial test function. -/
noncomputable section
namespace Arnold1987.Iter
open MeasureTheory Set Metric Function
open RadialEven

private theorem spherical_product {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (n : ℕ) (g : E → ℝ)
    (hs : ∀ (c : ℝ), 0 < c → ∀ z, g (c • z) = c^n * g z)
    (f : ℝ → ℝ) :
    (∫ z, g z * f ‖z‖ ∂μ) =
      (∫ x : sphere (0:E) 1, g x ∂μ.toSphere) *
      ∫ r : Ioi (0:ℝ), (r:ℝ)^n * f r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := by
  let G := fun z : sphere (0:E) 1 × Ioi (0:ℝ) => g z.1 * ((z.2:ℝ)^n * f z.2)
  calc
    _ = ∫ z : ({(0)}ᶜ : Set E), g z * f ‖(z:E)‖ ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x => g x * f ‖x‖),
        restrict_compl_singleton]
    _ = ∫ z, G (homeomorphUnitSphereProd E z) ∂(μ.comap (↑)) := by
      apply integral_congr_ae
      filter_upwards with z
      have hz : (0:ℝ) < ‖(z:E)‖ := norm_pos_iff.mpr z.property
      simp only [G, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
        hs _ (inv_pos.mpr hz), inv_pow]
      field_simp
    _ = ∫ z, G z ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) :=
      μ.measurePreserving_homeomorphUnitSphereProd.integral_comp (Homeomorph.measurableEmbedding _) G
    _ = _ := integral_prod_mul (fun x : sphere (0:E) 1 => g x)
      (fun r : Ioi (0:ℝ) => (r:ℝ)^n * f r)

private theorem spherical_ratio {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (n : ℕ) (g : E → ℝ)
    (hs : ∀ (c : ℝ), 0 < c → ∀ z, g (c • z) = c^n * g z) :
    ∃ C : ℝ, ∀ f : ℝ → ℝ, (∫ z, g z * f ‖z‖ ∂μ) = C * ∫ z, ‖z‖^n * f ‖z‖ ∂μ := by
  let C := (∫ x : sphere (0:E) 1, g x ∂μ.toSphere) / μ.toSphere.real univ
  haveI : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  have hc : μ.toSphere.real univ ≠ 0 := measureReal_univ_pos.ne'
  have hn : ∀ (c : ℝ), 0 < c → ∀ z : E, ‖c • z‖^n = c^n * ‖z‖^n := by
    intro c h z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h,mul_pow]
  have h1 (x : sphere (0:E) 1) : ‖(x:E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  refine ⟨C,fun f => ?_⟩
  rw [spherical_product μ n g hs f, spherical_product μ n (fun z => ‖z‖^n) hn f]
  simp only [h1, one_pow, integral_const, smul_eq_mul, mul_one, C]
  rw [← mul_assoc, div_mul_cancel₀ _ hc]

theorem radial_weighted_unrestricted (h j : ℕ) (g : Transverse (h+1) → ℝ)
    (hs : ∀ (c : ℝ), 0 < c → ∀ z, g (c • z) = c^(2*j) * g z) :
    ∃ K : ℝ, ∀ (v : ℝ) (f : ℝ → ℝ), Measurable f →
      (∫ z, g z * f (rad v z)) =
        ∫ r : ℝ, if |v| ≤ r then K * r * (r^2-v^2)^(h+j) * f r else 0 := by
  haveI : Nonempty (Fin (2*(h+1))) := ⟨⟨0,by omega⟩⟩
  obtain ⟨C,hC⟩ := spherical_ratio volume (2*j) g hs
  refine ⟨C * radialFactor h, ?_⟩
  intro v f hf
  let F := fun r : ℝ => (r^2-v^2)^j * f r
  have hf' : Measurable F := by unfold F; fun_prop
  rw [show (∫ z, g z * f (rad v z)) = C * ∫ z : Transverse (h+1), F (rad v z) from ?_,
      ← integral_const_mul]
  · have hrad := radialAll h v F hf'
    change (∫ z : Transverse (h+1), F (rad v z)) = _ at hrad
    rw [integral_const_mul, hrad, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    simp only [F, pow_add]
    split <;> ring
  · unfold rad
    rw [hC (fun x => f (Real.sqrt (v^2+x^2)))]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    change ‖z‖ ^ (2*j) * f (rad v z) = F (rad v z)
    have hsq : (rad v z)^2 - v^2 = ‖z‖^2 := by
      rw [rad, Real.sq_sqrt (by positivity), add_sub_cancel_left]
    rw [pow_mul]
    simp only [F, hsq]

theorem radial_weighted (h j : ℕ) (g : Transverse (h+1) → ℝ) (_hg : Continuous g)
    (hs : ∀ (c : ℝ) (z : Transverse (h+1)), g (c • z) = c^(2*j) * g z) :
    ∃ K : ℝ, ∀ (v : ℝ) (f : ℝ → ℝ), Measurable f →
      (∃ L M : ℝ, ∀ x, |f x| ≤ M ∧ (L < x → f x = 0)) →
      (∫ z, g z * f (rad v z)) =
        ∫ r : ℝ, if |v| ≤ r then K * r * (r^2-v^2)^(h+j) * f r else 0 := by
  obtain ⟨K,hK⟩ := radial_weighted_unrestricted h j g (fun c _ => hs c)
  exact ⟨K,fun v f hf _ => hK v f hf⟩

#print axioms radial_weighted
end Arnold1987.Iter
