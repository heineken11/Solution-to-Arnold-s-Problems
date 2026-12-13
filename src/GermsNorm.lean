import Germs
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Positivity

/-! Truncated absolute coefficient norms. -/
set_option maxHeartbeats 650000
noncomputable section
namespace ArnoldGerms
open PowerSeries Filter Finset

def J (x : S) (n : ℕ) : ℝ := ∑ i ∈ range n, ‖coeff i x‖

variable {h g x y : S} {k d r : ℕ}

theorem J_nonneg (x : S) (n : ℕ) : 0 ≤ J x n := sum_nonneg fun _ _ => norm_nonneg _

theorem J_add (x y : S) (n : ℕ) : J (x+y) n ≤ J x n + J y n := by
  unfold J
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [map_add]; exact norm_add_le _ _

theorem J_sub (x y : S) (n : ℕ) : J (x-y) n ≤ J x n + J y n := by
  unfold J
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [map_sub]; exact norm_sub_le _ _

theorem J_X (n : ℕ) : J X n ≤ 1 := by
  unfold J
  simp only [coeff_X,apply_ite,norm_one,norm_zero, sum_ite_eq']
  split <;> norm_num

theorem J_one (n : ℕ) : J 1 n ≤ 1 := by
  unfold J
  simp only [coeff_one,apply_ite,norm_one,norm_zero, sum_ite_eq']
  split <;> norm_num

theorem J_scale (x : S) (n : ℕ) (a : ℂ) : J (a • x) n = ‖a‖ * J x n := by
  simp [J, Finset.mul_sum]

theorem J_mono (x : S) {m n : ℕ} (hm : m ≤ n) : J x m ≤ J x n :=
  sum_le_sum_of_subset_of_nonneg (range_mono hm) (by intros; exact norm_nonneg _)

theorem J_zero_of_same {n : ℕ} (h : Same n x y) : J (x-y) n = 0 :=
  sum_eq_zero fun i hi => by rw [map_sub, h i (mem_range.mp hi), sub_self, norm_zero]

theorem J_mul (x y : S) (n : ℕ) : J (x*y) n ≤ J x n * J y n := by
  let f (p : ℕ × ℕ) := ‖coeff p.1 x‖ * ‖coeff p.2 y‖
  let D := (range n).sigma fun k => antidiagonal k
  let p : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun t => t.2
  have hp : Set.InjOn p D := by
    rintro ⟨i,u⟩ hi ⟨j,v⟩ hj huv
    change u = v at huv
    subst v
    have hu : u.1 + u.2 = i := mem_antidiagonal.mp (mem_sigma.mp hi).2
    have hv : u.1 + u.2 = j := mem_antidiagonal.mp (mem_sigma.mp hj).2
    rw [hu.symm.trans hv]
  have hs : D.image p ⊆ range n ×ˢ range n := by
    intro w hw
    obtain ⟨⟨i,u⟩,hi,rfl⟩ := mem_image.mp hw
    have h1 : i < n := mem_range.mp (mem_sigma.mp hi).1
    have h2 : u.1 + u.2 = i := mem_antidiagonal.mp (mem_sigma.mp hi).2
    exact mem_product.mpr ⟨mem_range.mpr (show u.1 < n by omega),
      mem_range.mpr (show u.2 < n by omega)⟩
  calc
    _ ≤ ∑ k ∈ range n, ∑ u ∈ antidiagonal k, f u := by
      apply sum_le_sum
      intro i _
      rw [coeff_mul]
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_mul _ _).le)
    _ = ∑ u ∈ D.image p, f u := by
      rw [sum_image hp, sum_sigma' (range n) (fun i => antidiagonal i) (fun _ u => f u)]
    _ ≤ ∑ u ∈ range n ×ˢ range n, f u :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by rw [sum_product]; simp [J,f,sum_mul,mul_sum]; rw [sum_comm]

theorem J_pow (x : S) (n i : ℕ) : J (x^i) n ≤ (J x n)^i := by
  induction i with
  | zero => rw [pow_zero,pow_zero]; exact J_one _
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact (J_mul _ _ _).trans (mul_le_mul_of_nonneg_right ih (J_nonneg x n))

theorem J_comp (h : S) (hx : Fix x) (n : ℕ) :
    J (comp h x) n ≤ ∑ i ∈ range n, ‖coeff i h‖ * (J x n)^i := by
  calc
    _ ≤ ∑ j ∈ range n, ∑ i ∈ range n, ‖coeff i h‖ * ‖coeff j (x^i)‖ := by
      apply sum_le_sum
      intro j hj
      rw [comp,coeff_subst' hx.sub,finsum_eq_sum_of_support_subset _ (s := range n)]
      · exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => by rw [smul_eq_mul,norm_mul])
      · intro i hi
        by_contra he
        have hji : j < i := (mem_range.mp hj).trans_le (not_lt.mp (mt mem_range.mpr he))
        apply hi
        simp only [pow_high hx hji,smul_zero]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (J_pow x n i) (norm_nonneg _)

theorem J_comp_lag (hh : coeff 1 h = 0) (hx : Fix x) (n : ℕ) :
    J (comp h x) (n+1) ≤ ∑ i ∈ range (n+1), ‖coeff i h‖ * (J x n)^i := by
  let y := x - monomial n (coeff n x)
  have hy : Fix y := by
    rw [Fix, ← coeff_zero_eq_constantCoeff_apply]
    unfold y
    rw [map_sub, coeff_monomial]
    split
    · subst n; simp
    · rw [coeff_zero_eq_constantCoeff_apply,show constantCoeff x = 0 from hx,sub_zero]
  have hxy : Same n x y := by
    intro i hi
    rw [show y = _ from rfl, map_sub,coeff_monomial,if_neg (ne_of_lt hi),sub_zero]
  have he : J y (n+1) = J x n := by
    unfold J
    rw [sum_range_succ, show coeff n y = 0 by simp [y,coeff_monomial_same],norm_zero,add_zero]
    exact sum_congr rfl fun i hi => congrArg norm (hxy i (mem_range.mp hi)).symm
  have hc : Same (n+1) (comp h x) (comp h y) := by
    rw [same_succ_iff]
    refine ⟨(same_refl n h).comp hxy hx hy, sub_eq_zero.mp ?_⟩
    rw [comp_inner h hxy hx hy,hh,zero_mul]
  have hec : J (comp h x) (n+1) = J (comp h y) (n+1) :=
    sum_congr rfl fun i hi => congrArg norm (hc i (mem_range.mp hi))
  rw [hec, ← he]
  exact J_comp _ hy _

#print axioms J_comp_lag
end ArnoldGerms
