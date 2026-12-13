import TubeBranch
noncomputable section
namespace Arnold1987.AllDims
open MeasureTheory MvPolynomial Filter Topology
variable {h d : ℕ} {e : ℝ} {M T : ℝ → ℝ → ℝ}

lemma IsPoly.zero : IsPoly (fun _ _ => 0) := ⟨0, by simp⟩
lemma IsPoly.neg (hm : IsPoly M) : IsPoly (fun a t => -M a t) := by
  obtain ⟨P,hP⟩ := hm
  exact ⟨-P,by simp [hP]⟩
lemma IsPoly.add (hm : IsPoly M) (ht : IsPoly T) : IsPoly (fun a t => M a t + T a t) := by
  obtain ⟨P,hP⟩ := hm
  obtain ⟨Q,hQ⟩ := ht
  exact ⟨P+Q,by simp [hP,hQ]⟩
lemma IsPoly.sub (hm : IsPoly M) (ht : IsPoly T) : IsPoly (fun a t => M a t - T a t) := by
  simpa only [sub_eq_add_neg] using hm.add ht.neg
lemma IsPoly.flip (hm : IsPoly M) (s u : ℝ) : IsPoly (fun a t => M (s*a) (u*t)) := by
  obtain ⟨P,hP⟩ := hm
  let f : Fin 3 → Poly := fun i => if i = 0 then C s * X 0 else if i = 1 then C u * X 1 else 0
  refine ⟨eval₂Hom C f P,?_⟩
  intro a t
  dsimp only
  rw [hP]
  clear hP
  induction P using MvPolynomial.induction_on with
  | C k => rw [eval₂Hom_C,eval_C,eval_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,eval_X]
    have eq : eval₂Hom (C : ℝ →+* Poly) f (X i : Poly) = f i := eval₂_X _ _ _
    rw [eq]
    unfold f point
    split_ifs <;> simp +decide

lemma IsPoly.fa (hm : IsPoly M) : IsPoly (fun a t => M (-a) t) := by
  simpa using hm.flip (-1) 1
lemma IsPoly.ft (hm : IsPoly M) : IsPoly (fun a t => M a (-t)) := by
  simpa using hm.flip 1 (-1)

lemma mass_poly (h d : ℕ) (e : ℝ) : IsPoly (fun a _ => mass h d e a) := by
  refine ⟨X 0 ^ (2*h+1) * C (volume.real (tubeAll h d e)),?_⟩
  intro a t
  rw [map_mul,map_pow,eval_X,eval_C]
  rfl

lemma IsPoly.analytic (hm : IsPoly M) : AnalyticOnNhd ℝ (fun x : ℝ × ℝ => M x.1 x.2) Set.univ := by
  obtain ⟨P,hP⟩ := hm
  intro x _
  simp only [hP]
  clear hP
  induction P using MvPolynomial.induction_on with
  | C k => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    apply hp.fun_mul
    unfold point
    split_ifs
    · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
    · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
    · exact analyticAt_const

lemma IsPoly.ident (hm : IsPoly M) (ht : IsPoly T) (a t : ℝ)
    (hh : ∀ᶠ x : ℝ × ℝ in 𝓝 (a,t), M x.1 x.2 = T x.1 x.2) : ∀ u v, M u v = T u v := by
  intro u v
  exact congrFun (hm.analytic.eq_of_eventuallyEq ht.analytic (z₀ := (a,t)) hh) (u,v)

theorem existence (h : ℕ) (hd : 0 < d) (he : 0 < e) : Nonempty (Caps h d e) := by
  obtain ⟨P,hP⟩ := Higher.polySlice_poly hd he (polyAll h) (X 0) (X 1) (-(X 1+X 0))
  obtain ⟨Q,hQ⟩ := Higher.polySlice_poly hd he (polyAll h) (X 0) (X 1) (C (-e))
  refine ⟨fun a t => eval (point a t 0) (C (radialFactor h) * P),
    fun a t => eval (point a t 0) (C (radialFactor h) * Q), ⟨_,fun _ _ => rfl⟩,
    ⟨_,fun _ _ => rfl⟩, ?_, ?_⟩
  · intro a t b hu hl hr
    have hh := hP (point a t 0) b
    simp only [map_neg,map_add,eval_X,show point a t 0 0 = a from rfl,
      show point a t 0 1 = t from rfl] at hh
    dsimp only
    rw [map_mul,eval_C,hh hu]
    rw [lower,max_eq_right (by linarith),min_eq_right (by linarith)]
  · intro a t b hu hr
    have hh := hQ (point a t 0) b
    simp only [eval_C,eval_X,show point a t 0 0 = a from rfl,
      show point a t 0 1 = t from rfl] at hh
    dsimp only
    rw [map_mul,eval_C,hh hu]
    rw [lower,max_eq_left (by linarith),min_eq_right (by linarith)]

lemma noCap (h : ℕ) (he : 0 < e) (a t : ℝ) (b : Transverse d) (ha : t+a ≤ -e) :
    (∫ y, polySlice (polyAll h) e a t b y) = 0 := by
  apply integral_eq_zero_of_ae
  have hn : ∀ᵐ y : ℝ × Transverse d, y ≠ (e,0) := by
    rw [ae_iff, MeasureTheory.Measure.volume_eq_prod]
    simp [← Set.singleton_prod_singleton]
  filter_upwards [hn] with y hy
  unfold polySlice
  apply if_neg
  rintro ⟨hr,hs⟩
  have heq : y.1 = e := by
    have h' := (abs_le.mp (bound2 y.1 e he.le (by linarith [sq_nonneg ‖y.2‖]))).2
    linarith
  rw [heq] at hr
  have hz : y.2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖y.2‖])
  exact hy (Prod.ext heq hz)

lemma Caps.eval_part (P : Caps h d e) (he : 0 < e) (a t : ℝ) (b : Transverse d)
    (hu : a^2+‖b‖^2=1) :
    part P.M P.T e a t = radialFactor h * (∫ y, polySlice (polyAll h) e a t b y) := by
  unfold part
  split
  next h' => rw [noCap h he a t b h',mul_zero]
  next h' =>
    split
    next ht => exact P.full _ _ b hu ht
    next ht => exact P.mid _ _ b hu (by linarith) (by linarith)

lemma Caps.eval_value (P : Caps h d e) (he : 0 < e) (a t : ℝ) (b : Transverse d)
    (hu : a^2+‖b‖^2=1) :
    value P.M P.T e a t = reducedAll h e a t b := by
  rw [value,P.eval_part he a t b hu,P.eval_part he (-a) t b (by rwa [neg_sq]),reducedAll,mul_sub]

theorem Caps.cut (P : Caps h d e) (he : 0 < e) (he1 : e < 1)
    (p : ℝ) (q : Transverse (h+1)) (b : Transverse d) (c : ℝ)
    (hw : 0 < normAll p q b) (ha : 0 < aAll p q b) :
    aAll p q b ^ (2*h+1) * cutAll e p q b c =
      value P.M P.T e (aAll p q b) (c/normAll p q b) := by
  rw [volume_reductionAll he he1 p q b c hw ha,P.eval_value he _ _ _ (unitAll _ _ _ hw)]

lemma unitB (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ b : Transverse d, a^2+‖b‖^2=1 := by
  refine ⟨EuclideanSpace.single (⟨0,by omega⟩ : Fin (2*d)) (Real.sqrt (1-a^2)), ?_⟩
  rw [EuclideanSpace.norm_single,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by nlinarith)]
  ring

lemma norm_unit (h : ℕ) (a : ℝ) (b : Transverse d) (hu : a^2+‖b‖^2=1) :
    normAll a (0 : Transverse (h+1)) b = 1 := by
  simp [normAll,hu]

lemma a_unit (h : ℕ) (a : ℝ) (ha : 0 ≤ a) (b : Transverse d) (hu : a^2+‖b‖^2=1) :
    aAll a (0 : Transverse (h+1)) b = a := by
  rw [aAll, norm_unit _ _ _ hu,norm_zero,zero_pow (by decide),add_zero,Real.sqrt_sq ha,div_one]
