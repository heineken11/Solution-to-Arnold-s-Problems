import LowLabel
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {D : ℝ} {m : ℕ}

private theorem phase_add (g : Space D) (c : ℂ) (hc : Complex.exp c = 1) :
    ∃ L, Phase D g.fn (turn D g.fn) (fun x => (c + lift (Z D g.fn) x).im) L := by
  let z := Z D g.fn
  let u := fun x => c + lift z x
  obtain ⟨hs,he,hd⟩ := lift_spec g.hyp.smoothZ g.hyp.nz
  have he' (x : ℝ) : Complex.exp (u x) = z x := by
    unfold u z
    rw [Complex.exp_add,hc,one_mul,he]
  have hs' : ContDiff ℝ ∞ u := contDiff_const.add hs
  have hm (x : ℝ) : HasDerivAt (fun s => u (s+2*π) - u s) 0 x := by
    have hh := ((hd (x+2*π)).const_add c).comp_add_const x (2*π)
    convert hh.sub ((hd x).const_add c) using 1
    rw [g.hyp.perZ x, per_deriv g.hyp.perZ x]
    ring
  refine ⟨fun x => (u x).re, Complex.imCLM.contDiff.comp hs',
    Complex.reCLM.contDiff.comp hs', ?_, ?_, ?_, ?_⟩
  · intro x
    have hv := is_const_of_deriv_eq_zero (fun s => (hm s).differentiableAt)
      (fun s => (hm s).deriv) x 0
    have hi := congrArg Complex.im hv
    simp only [u,z,zero_add, Complex.sub_im,Complex.add_im,turn] at hi ⊢
    linarith
  · intro x
    have hn := congrArg norm ((he' (x + 2*π)).trans ((g.hyp.perZ x).trans (he' x).symm))
    rw [Complex.norm_exp, Complex.norm_exp] at hn
    exact Real.exp_injective hn
  · intro x
    simpa [Z, Complex.exp_re, u, z] using congrArg Complex.re (he' x).symm
  · intro x
    simpa [Z, Complex.exp_im, u, z] using congrArg Complex.im (he' x).symm

theorem local_phase (f : Space D) :
    ∃ U : Set (Space D), IsOpen U ∧ f ∈ U ∧ ∃ A : Space D → ℝ → ℝ,
      (∀ g ∈ U, ∃ L, Phase D g.fn (turn D f.fn) (A g) L) ∧
      ∀ x, ContinuousOn (fun g => A g x) U := by
  let z (g : Space D) := Z D g.fn 0
  let w (g : Space D) := z g / z f
  let c (g : Space D) := Complex.log (z f) + Complex.log (w g) - Complex.log (z g)
  have hc : Continuous w := (cont_z.comp (continuous_id.prodMk continuous_const)).div_const _
  let T (g : Space D) := turn D g.fn
  let U := (w ⁻¹' Complex.slitPlane) ∩ (T ⁻¹' Ioo (T f-2*π) (T f+2*π))
  have hu : f ∈ U := by
    have hn : z f ≠ 0 := f.hyp.nz 0
    exact ⟨show w f ∈ Complex.slitPlane from by
      rw [show w f = 1 from div_self hn]; exact Complex.one_mem_slitPlane,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  refine ⟨U, (Complex.isOpen_slitPlane.preimage hc).inter (isOpen_Ioo.preimage cont_turn),
    hu, fun g x => (c g + lift (Z D g.fn) x).im,?_,?_⟩
  · intro g hg
    have ht : turn D f.fn = turn D g.fn := by
      obtain ⟨k,hk⟩ := turn_integral f.hyp
      obtain ⟨n,hn⟩ := turn_integral g.hyp
      have hh : T g ∈ Ioo (T f-2*π) (T f+2*π) := hg.2
      simp only [T,hk,hn,mem_Ioo] at hh
      have h1 : k-1 < n := by
        have h1' : (k:ℝ)-1 < n := lt_of_mul_lt_mul_right
          (show ((k:ℝ)-1)*(2*π) < n*(2*π) by linarith [hh.1]) (by positivity)
        exact_mod_cast h1'
      have h2 : n < k+1 := by
        have h2' : (n:ℝ) < k+1 := lt_of_mul_lt_mul_right
          (show (n:ℝ)*(2*π) < (k+1:ℝ)*(2*π) by linarith [hh.2]) (by positivity)
        exact_mod_cast h2'
      rw [hk,hn,show k=n by omega]
    rw [ht]
    apply phase_add
    have hf : z f ≠ 0 := f.hyp.nz 0
    have hz : z g ≠ 0 := g.hyp.nz 0
    unfold c w
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hf,
      Complex.exp_log (div_ne_zero hz hf), Complex.exp_log hz]
    field_simp
  · intro x
    have hd : Continuous (uncurry fun (g : Space D) t => deriv (Z D g.fn) t / Z D g.fn t) :=
      cont_dz.div cont_z (fun p => p.1.hyp.nz _)
    have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ:=MeasureTheory.volume) hd 0 x
    have hr := (continuousOn_const (c:=Complex.log (z f))).add
      (hc.continuousOn.clog (s:=U) (fun _ hg => hg.1))
    have ht := Complex.continuous_im.comp_continuousOn (hr.add hi.continuousOn)
    simpa only [c,lift,z,← add_assoc,sub_add_cancel] using ht

private theorem step_surjective {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (hb : 0 < b) (hs : ∀ x, f (x+a) = f x + b) : Surjective f := by
  have hn (n : ℕ) (x : ℝ) : f (x + n*a) = f x + n*b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hs, ih]
      ring
  intro y
  obtain ⟨n,h⟩ := exists_nat_gt ((y - f 0) / b)
  obtain ⟨k,hk⟩ := exists_nat_gt ((f 0 - y) / b)
  have h1 := hn n 0
  have h2 := hn k (-(k*a))
  rw [zero_add] at h1
  rw [neg_add_cancel] at h2
  obtain ⟨x, _, he⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (-(k*a))) (mem_univ (n*a)) hf.continuousOn
    (show y ∈ Icc (f (-(k*a))) (f (n*a)) from
      ⟨by linarith [(div_lt_iff₀ hb).mp hk], by linarith [(div_lt_iff₀ hb).mp h]⟩)
  exact ⟨x, he⟩

private theorem phase_levels {A L : ℝ → ℝ} {g : Space D}
    (hd : D < 0) (hm : 0 < m) (h : Phase D g.fn (-((m:ℝ)*(2*π))) A L) :
    let u := fun i : ℤ => invFun (-A) (i*π)
    RootLabel D m g u ∧ ∀ (i : ℤ) (x : ℝ),
      (x < u i ↔ -A x < (i:ℝ)*π) ∧ (u i < x ↔ (i:ℝ)*π < -A x) := by
  let u := fun i : ℤ => invFun (-A) (i*π)
  have hsurj : Surjective (-A) := step_surjective h.smA.continuous.neg
    (show 0 < (m:ℝ)*(2*π) by positivity) (a:=2*π)
    (fun x => by simp only [Pi.neg_apply,h.step]; ring)
  have he (i : ℤ) : -A (u i) = (i:ℝ)*π := invFun_eq (hsurj _)
  have hz (x : ℝ) : g.fn x = 0 ↔ Real.sin (-A x) = 0 := by
    rw [Real.sin_neg, neg_eq_zero]
    exact Hyper.root_iff h hd.ne _
  have hx (i : ℤ) : g.fn (u i) = 0 :=
    (hz _).mpr (Real.sin_eq_zero_iff.mpr ⟨i,(he i).symm⟩)
  have hc (i : ℤ) (x : ℝ) (hx' : (-A) x = (-A) (u i)) : 0 < deriv (-A) x := by
    rw [deriv.neg, g.hyp.at_root h (hx i) x (neg_injective hx')]
    exact neg_pos.mpr hd
  have hr (i : ℤ) (x : ℝ) : x < u i ↔ -A x < (i:ℝ)*π := by
    rw [← he i]
    refine ⟨fun hxy => crossing_left h.smA.neg hxy (hc i),fun hxy => ?_⟩
    by_contra! hle
    rcases hle.eq_or_lt with he|hl
    · exact hxy.ne (congrArg (-A) he.symm)
    · exact hxy.not_ge (crossing_pos h.smA.neg hl (hc i)).le
  have hl (i : ℤ) (x : ℝ) : u i < x ↔ (i:ℝ)*π < -A x := by
    rw [← he i]
    refine ⟨fun hxy => crossing_pos h.smA.neg hxy (hc i),fun hxy => ?_⟩
    by_contra! hle
    rcases hle.eq_or_lt with he|h'
    · exact hxy.ne (congrArg (-A) he.symm)
    · exact hxy.not_ge (crossing_left h.smA.neg h' (hc i)).le
  have hu (i : ℤ) (x : ℝ) (hxi : -A x = (i:ℝ)*π) : u i = x :=
    le_antisymm (not_lt.mp (fun h => (hr i x).mp h |>.ne <| hxi))
      (not_lt.mp (fun h => (hl i x).mp h |>.ne <| hxi.symm))
  refine ⟨⟨?_,?_,?_,?_⟩,fun i x => ⟨hr i x,hl i x⟩⟩
  · intro i j hij
    apply (hr j (u i)).mpr
    rw [he]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos
  · intro i
    apply hu
    rw [h.step]
    push_cast
    linarith [he i]
  · intro x
    constructor
    · intro hx'
      obtain ⟨i,hi⟩ := Real.sin_eq_zero_iff.mp ((hz x).mp hx')
      exact ⟨i,hu i x hi.symm⟩
    · rintro ⟨i,rfl⟩
      exact hx i
  · intro i
    have he' : Real.cos (A (u i)) = (-1:ℝ)^i := by
      rw [← Real.cos_neg,he]
      simpa using Real.cos_add_int_mul_pi 0 i
    change 0 < deriv g.fn (u i) ↔ _
    rw [h.cos,he', mul_pos_iff_of_pos_left (Real.exp_pos _)]
    rcases Int.even_or_odd i with h|h
    · rw [h.neg_one_zpow]
      exact iff_of_true zero_lt_one h
    · rw [h.neg_one_zpow]
      exact iff_of_false (by norm_num) (Int.not_even_iff_odd.mpr h)


/-- Near each function with negative winding, the real lifts of its roots
can be labelled continuously, simultaneously for all indices. -/
theorem local_labels (hd : D < 0) (hm : 0 < m) (f : Space D)
    (ht : turn D f.fn = -((m:ℝ)*(2*π))) :
    ∃ U : Set (Space D), IsOpen U ∧ f ∈ U ∧ ∃ u : Space D → ℤ → ℝ,
      (∀ g ∈ U, RootLabel D m g (u g)) ∧ ∀ i, ContinuousOn (fun g => u g i) U := by
  obtain ⟨U,hu,hf,A,ha,hc⟩ := local_phase f
  rw [ht] at ha
  let u := fun (g : Space D) (i : ℤ) => invFun (-(A g)) (i*π)
  have he (g) (hg : g ∈ U) : RootLabel D m g (u g) ∧ ∀ (i : ℤ) (x : ℝ),
      (x < u g i ↔ -A g x < (i:ℝ)*π) ∧ (u g i < x ↔ (i:ℝ)*π < -A g x) := by
    obtain ⟨L,hL⟩ := ha g hg
    exact phase_levels hd hm hL
  refine ⟨U,hu,hf,u,fun g hg => (he g hg).1,?_⟩
  intro i g hg
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have hlt := ((he g hg).2 i x).1.mp hx
    filter_upwards [self_mem_nhdsWithin, ((hc x g hg).neg.tendsto.eventually
      (eventually_lt_nhds hlt))] with k hk hlt'
    exact ((he k hk).2 i x).1.mpr hlt'
  · intro x hx
    have hlt := ((he g hg).2 i x).2.mp hx
    filter_upwards [self_mem_nhdsWithin, ((hc x g hg).neg.tendsto.eventually
      (eventually_gt_nhds hlt))] with k hk hlt'
    exact ((he k hk).2 i x).2.mpr hlt'

#print axioms local_labels
end ArnoldHyper
