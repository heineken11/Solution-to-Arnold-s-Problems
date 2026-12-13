import HyperbolicRoots
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {F G : ℝ → ℝ}

def profile {m : ℕ} (v : Fin (2*m) → ℝ) (x : ℝ) := ∏ i, Real.sin ((x - v i)/2)

def curvature (F : ℝ → ℝ) (x : ℝ) := deriv F x ^2 - F x * deriv (deriv F) x

theorem curvature_mul (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (x : ℝ) :
    curvature (fun y => F y * G y) x = F x ^2 * curvature G x + G x ^2 * curvature F x := by
  have hd : deriv (fun y => F y * G y) = fun y => deriv F y * G y + F y * deriv G y :=
    funext fun y => ((diff hf y).fun_mul (diff hg y)).deriv
  unfold curvature
  rw [hd, (((diff (contDiff_infty_iff_deriv.mp hf).2 x).fun_mul (diff hg x)).fun_add
    ((diff hf x).fun_mul (diff (contDiff_infty_iff_deriv.mp hg).2 x))).deriv]
  ring

def wave (a x : ℝ) := Real.sin ((x-a)/2)

theorem wave_sm (a : ℝ) : ContDiff ℝ ∞ (wave a) := by unfold wave; fun_prop

theorem wave_curvature (a x : ℝ) : curvature (wave a) x = 1/4 := by
  have dd (s : ℝ) := ((hasDerivAt_id' s).sub_const a).div_const 2
  have he : deriv (wave a) = fun s => Real.cos ((s-a)/2)*(1/2) :=
    funext fun s => (dd s).sin.deriv
  rw [curvature, he, ((dd x).cos.mul_const _).deriv]
  unfold wave
  linear_combination (1/4) * Real.sin_sq_add_cos_sq ((x-a)/2)

theorem wave_disjoint {a b x : ℝ} (ha : a ∈ Ico (0:ℝ) (2*π)) (hb : b ∈ Ico (0:ℝ) (2*π))
    (h1 : wave a x = 0) (h2 : wave b x = 0) : a = b := by
  obtain ⟨i,hi⟩ := Real.sin_eq_zero_iff.mp h1
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp h2
  have hlt : i < j+1 := by
    have hh : (i:ℝ)*π < (↑(j+1:ℤ):ℝ)*π := by push_cast; linarith [ha.1,hb.2]
    exact_mod_cast lt_of_mul_lt_mul_right hh Real.pi_pos.le
  have hgt : j < i+1 := by
    have hh : (j:ℝ)*π < (↑(i+1:ℤ):ℝ)*π := by push_cast; linarith [hb.1,ha.2]
    exact_mod_cast lt_of_mul_lt_mul_right hh Real.pi_pos.le
  have : i = j := by omega
  subst i; linarith

theorem profile_info {m : ℕ} (v : Fin (2*m) → ℝ) (hv : StrictMono v)
    (hw : ∀ i, v i ∈ Ioo (0:ℝ) (2*π)) (s : Finset (Fin (2*m))) :
    let f := fun x => ∏ i ∈ s, wave (v i) x
    ContDiff ℝ ∞ f ∧ ∀ x, 0 ≤ curvature f x ∧ (f x = 0 → 0 < curvature f x) := by
  induction s using Finset.induction_on with
  | empty => simp [curvature,contDiff_const]
  | @insert a s ha ih =>
    let g (x : ℝ) := ∏ i ∈ s, wave (v i) x
    have hg : ContDiff ℝ ∞ g := ih.1
    simp only [Finset.prod_insert ha]
    refine ⟨(wave_sm _).mul hg, ?_⟩
    intro x
    have hp := ih.2 x
    have hg0 : 0 ≤ curvature g x := hp.1
    have hg1 : g x = 0 → 0 < curvature g x := hp.2
    rw [curvature_mul (wave_sm _) hg, wave_curvature]
    have hpos : 0 < wave (v a) x ^2 * curvature g x + g x ^2 * (1/4) := by
      by_cases he : g x = 0
      · have hk : wave (v a) x ≠ 0 := by
          intro h
          obtain ⟨i,hi,hh⟩ := Finset.prod_eq_zero_iff.mp he
          have hc := wave_disjoint (Ioo_subset_Ico_self (hw a)) (Ioo_subset_Ico_self (hw i)) h hh
          exact ha ((hv.injective hc).symm ▸ hi)
        exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hk) (hg1 he))
          (mul_nonneg (sq_nonneg _) (by norm_num))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hg0)
          (mul_pos (sq_pos_of_ne_zero he) (by norm_num))
    exact ⟨hpos.le,fun _ => hpos⟩

theorem profile_period {m : ℕ} (v : Fin (2*m) → ℝ) : Periodic (profile v) (2*π) := by
  intro x
  have he (i : Fin (2*m)) : sin ((x+2*π-v i)/2) = (-1)*sin ((x-v i)/2) := by
    rw [show (x+2*π-v i)/2 = (x-v i)/2 + π by ring, Real.sin_add_pi]
    ring
  simp only [profile, he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, (even_two_mul m).neg_one_pow, one_mul]

theorem sorted_product {D : ℝ} (hd : D < 0) {m : ℕ} (_hm : 0 < m) (v : Fin (2*m) → ℝ)
    (hv : StrictMono v) (hw : ∀ i, v i ∈ Ioo (0:ℝ) (2*π)) :
    Hyper D (profile v) ∧ 0 < profile v 0 ∧ roots (profile v) 0 = Set.range v := by
  have hu := profile_info v hv hw Finset.univ
  refine ⟨⟨hu.1,profile_period v,?_⟩,?_,?_⟩
  · intro x
    have hk : 0 ≤ curvature (profile v) x ∧
        (profile v x = 0 → 0 < curvature (profile v) x) := hu.2 x
    have hp : 0 < (D*profile v x)^2 + (deriv (profile v) x)^2 + (-D)*curvature (profile v) x := by
      by_cases he : profile v x = 0
      · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_pos (neg_pos.mpr hd) (hk.2 he))
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero hd.ne he)) (sq_nonneg _))
          (mul_nonneg (neg_pos.mpr hd).le hk.1)
    have hneg := mul_neg_of_neg_of_pos (show D-1 < 0 by linarith) hp
    convert hneg using 1
    unfold det curvature
    ring
  · have he (i : Fin (2*m)) : sin ((0-v i)/2) = (-1)*sin (v i / 2) := by
      rw [zero_sub, neg_div, Real.sin_neg]; ring
    simp only [profile, he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, (even_two_mul m).neg_one_pow, one_mul]
    exact Finset.prod_pos fun i _ => Real.sin_pos_of_pos_of_lt_pi (by linarith [(hw i).1])
      (by linarith [(hw i).2])
  · ext x
    constructor
    · rintro ⟨h,hh⟩
      obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hh
      exact ⟨i,wave_disjoint (Ioo_subset_Ico_self (hw i)) (by simpa using h) hi (by simp [wave])⟩
    · rintro ⟨i,rfl⟩
      refine ⟨by simpa using Ioo_subset_Ico_self (hw i), ?_⟩
      unfold profile
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

#print axioms sorted_product
end ArnoldHyper



