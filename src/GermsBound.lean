import GermsNorm

/-! A coefficient majorant for the inverse of a resonant word operation.
The estimate is finite at every truncation, so there is no assumption of
convergence in its proof. -/
set_option maxHeartbeats 850000
noncomputable section
namespace ArnoldGerms
open PowerSeries Filter Finset

structure Small (r : ℝ) (d : ℕ) : Prop where
  pos : 0 < r
  half : r < 1 / 2
  gain : (1 + 2*r)^(d+2) < 3 / 2

theorem small_exists (d : ℕ) {p : ℝ} (hp : 0 < p) : ∃ r : ℝ, 0 < r ∧ r < p ∧ Small r d := by
  have hc : Continuous (fun r : ℝ => (1 + 2*r)^(d+2)) := by fun_prop
  have ht := hc.continuousAt (x := 0)
  have he := (ht.eventually (gt_mem_nhds (show (fun r : ℝ => (1 + 2*r)^(d+2)) 0 < 3/2 by norm_num)))
  obtain ⟨ε,hε,he'⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨r,h1,h2⟩ := exists_between (lt_min hp (lt_min hε (show (0:ℝ) < 1/2 by norm_num)))
  obtain ⟨hrp,hr⟩ := lt_min_iff.mp h2
  obtain ⟨hre,hrh⟩ := lt_min_iff.mp hr
  exact ⟨r,h1,hrp,h1,hrh,he' (by simpa [Real.dist_eq, abs_of_pos h1] using hre : dist r 0 < ε)⟩

variable {h x : S} {k d : ℕ} {r : ℝ}

/-- The exact gain of the cyclic rotation on the coefficient of degree i. -/
theorem rotation_gain (hh : Fix h) (t : Word) (i : ℕ) (u : ℝ) :
    (2:ℝ)^d * (‖coeff i (run h (true::t) - X)‖ * u^i) =
      ‖coeff i (run h (word t) - X)‖ * (2^(d+1) * (u/2)^i) := by
  have he : coeff i (run h (true::t) - X) * b^i =
      b * coeff i (run h (word t) - X) := by
    rw [map_sub,map_sub,run_L hh,run_word hh,coeff_smul,smul_eq_mul,coeff_X]
    split <;> rename_i hh'
    · subst i; ring
    ring
  have hn := congrArg norm he
  rw [norm_mul,norm_mul,norm_pow,show ‖b‖ = 2 by simp [b]] at hn
  rw [div_pow,pow_succ]
  field_simp
  nlinarith only [congrArg (fun y : ℝ => y * u^i) hn]

theorem small_main (hr : Small r d) {u : ℝ} (hp : 0 ≤ u) (hu : u ≤ 1 + 2*r)
    {i : ℕ} (hi : d+2 ≤ i) :
    2^(d+1) * (u/2)^i ≤ 3/4 := by
  have h := pow_le_pow_of_le_one (show 0 ≤ u/2 by linarith)
    (show u/2 ≤ 1 by linarith [hr.half]) hi
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^(d+1))).trans ?_
  have h2 := pow_le_pow_left₀ hp hu (d+2)
  rw [div_pow, pow_succ (2:ℝ) (d+1)]
  field_simp
  linarith [hr.gain]

theorem small_lead (hr : Small r d) {u : ℝ} (hp : 0 ≤ u) (hu : u ≤ 1 + 2*r) :
    2^(d+1) * (u/2)^(d+1) ≤ 2 := by
  rw [div_pow]
  field_simp
  have h1 := pow_le_pow_left₀ hp hu (d+1)
  have h2 := pow_le_pow_right₀ (show 1 ≤ 1 + 2*r by linarith [hr.pos])
    (show d+1 ≤ d+2 by omega)
  linarith [hr.gain]

theorem rotation_bound (hh : Fix h) (t : Word) (hd : 0 < d) (hr : Small r d)
    (hs : Same (d+1) (run h (word t)) X)
    (n : ℕ) (hx : Fix x) (hJ : J x n ≤ 1 + 2*r) :
    (2:ℝ)^d * J (comp (run h (true::t) - X) x) (n+1) ≤
      3/4 * J (run h (word t)-X) (n+1) + 2 * ‖coeff (d+1) (run h (word t)-X)‖ := by
  have h1 : coeff 1 (run h (true::t) - X) = 0 := by
    rw [map_sub,rotate_same hh t hs 1 (by omega),sub_self]
  refine (mul_le_mul_of_nonneg_left (J_comp_lag h1 hx n) (by positivity : 0 ≤ (2:ℝ)^d)).trans ?_
  let f := run h (word t)-X
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range (n+1),
        (3/4 * ‖coeff i f‖ + if i = d+1 then 2 * ‖coeff (d+1) f‖ else 0) := by
      apply sum_le_sum
      intro i hi
      rw [rotation_gain hh t i]
      change ‖coeff i f‖ * _ ≤ _
      rcases lt_trichotomy i (d+1) with hi' | hi' | hi'
      · have hz : coeff i f = 0 := by rw [show f = _ from rfl, map_sub,hs _ hi',sub_self]
        rw [hz,norm_zero,if_neg (ne_of_lt hi')]
        ring_nf
        exact le_rfl
      · subst i
        rw [if_pos rfl]
        have hl := mul_le_mul_of_nonneg_left (small_lead hr (J_nonneg x n) hJ)
          (norm_nonneg (coeff (d+1) f))
        linarith [norm_nonneg (coeff (d+1) f)]
      · rw [if_neg (ne_of_gt hi'),add_zero,mul_comm]
        exact mul_le_mul_of_nonneg_right (small_main hr (J_nonneg x n) hJ hi') (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_ite_eq']
      apply add_le_add (le_refl _)
      split
      · exact le_rfl
      exact mul_nonneg (by norm_num) (norm_nonneg _)

#print axioms rotation_bound
end ArnoldGerms
