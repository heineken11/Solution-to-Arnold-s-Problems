import GermsAnalytic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Arnold 1992-5 in arbitrary positive dimension
The formal local algebra uses ℂ⟦z⟧⟦Y₁,…,Yₙ⟧. Setting all the transverse
variables to zero leaves precisely the one-variable fixed point quotient.
-/
set_option maxHeartbeats 850000
noncomputable section
namespace ArnoldGerms.Higher
open Filter Topology
abbrev R (n : ℕ) := MvPowerSeries (Fin n) S

section Transverse
open MvPowerSeries
variable {n : ℕ}

theorem strip (J : Ideal (R n)) (hx : ∀ i, X i ∈ J) (s : Finset (Fin n)) (h : R n)
    (hz : ∀ p : Fin n →₀ ℕ, (∀ i ∈ s, p i = 0) → coeff p h = 0) : h ∈ J := by
  induction s using Finset.induction_on generalizing h with
  | empty =>
    have : h = 0 := by
      ext p : 1
      rw [map_zero]
      exact hz p (by simp)
    rw [this]
    exact J.zero_mem
  | insert i s _ ih =>
    let g : R n := fun p => if p i = 0 then coeff p h else 0
    have hg : g ∈ J := by
      apply ih
      intro p hp
      change (if p i = 0 then coeff p h else 0) = 0
      split
      · apply hz
        simpa [Finset.forall_mem_insert] using And.intro ‹p i = 0› hp
      · rfl
    have hd : X i ∣ h - g := by
      apply X_dvd_iff.mpr
      intro p hp
      rw [map_sub]
      change coeff p h - (if p i = 0 then coeff p h else 0) = 0
      simp [hp]
    simpa using J.add_mem (J.mem_of_dvd hd (hx i)) hg

def fixedIdeal (n : ℕ) (f : S) (a : ℂ) : Ideal (R n) :=
  Ideal.span (insert (C f) (Set.range fun i : Fin n => a • X i))

theorem mem_fixed {f : S} {a : ℂ} (ha : a ≠ 0) (h : R n) :
    h ∈ fixedIdeal n f a ↔ f ∣ constantCoeff h := by
  let J := fixedIdeal n f a
  constructor
  · have hs : J ≤ Ideal.comap constantCoeff (Ideal.span {f}) := by
      apply Ideal.span_le.mpr
      rintro y (rfl | ⟨i,rfl⟩) <;>
        simp [Ideal.mem_span_singleton,constantCoeff_smul]
    exact fun hh => Ideal.mem_span_singleton.mp (hs hh)
  · intro hd
    have hx : ∀ i, X i ∈ J := by
      intro i
      have hh : a • X i ∈ J := Ideal.subset_span (Or.inr ⟨i,rfl⟩)
      have t := J.mul_mem_left (algebraMap ℂ _ a⁻¹) hh
      rwa [← Algebra.smul_def,inv_smul_smul₀ ha] at t
    have hz : h - C (constantCoeff h) ∈ J := by
      apply strip J hx Finset.univ
      intro p hp
      have hp0 : p = 0 := Finsupp.ext fun i => hp i (Finset.mem_univ _)
      rw [hp0,coeff_zero_eq_constantCoeff,map_sub,constantCoeff_C,sub_self]
    have hc : C (constantCoeff h) ∈ J := J.mem_of_dvd (map_dvd C hd)
      (Ideal.subset_span (Or.inl rfl))
    simpa using J.add_mem hz hc
end Transverse

open PowerSeries
theorem dvd_order {f : S} (hf : f ≠ 0) (g : S) :
    f ∣ g ↔ ∀ i < (order f).toNat, coeff i g = 0 := by
  rw [← X_pow_dvd_iff]
  have hu : IsUnit f.divXPowOrder :=
    isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
      (mt constantCoeff_divXPowOrder_eq_zero_iff.mp hf))
  refine ⟨fun h => dvd_trans X_pow_order_dvd h,fun h => dvd_trans ?_ h⟩
  have he : X ^ f.order.toNat * f.divXPowOrder ∣ X ^ f.order.toNat := by
    obtain ⟨v,hv⟩ := hu.exists_right_inv
    exact ⟨v, by rw [mul_assoc,hv,mul_one]⟩
  rwa [X_pow_order_mul_divXPowOrder] at he

def slice (n d : ℕ) : R n →ₗ[ℂ] Fin d → ℂ where
  toFun x i := coeff i.val (MvPowerSeries.constantCoeff x)
  map_add' x y := by ext i : 1; simp
  map_smul' a x := by ext i : 1; simp [MvPowerSeries.constantCoeff_smul]

theorem slice_surj (n d : ℕ) : Function.Surjective (slice n d) := by
  intro v
  refine ⟨MvPowerSeries.C (PowerSeries.mk fun i => if hi : i < d then v ⟨i,hi⟩ else 0),?_⟩
  ext i : 1
  simp [slice,i.isLt]

theorem ker_slice {f : S} (hf : f ≠ 0) {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    (fixedIdeal n f a).restrictScalars ℂ = LinearMap.ker (slice n f.order.toNat) := by
  ext h
  rw [LinearMap.mem_ker,Submodule.restrictScalars_mem,mem_fixed ha,dvd_order hf]
  constructor
  · intro hh
    exact funext fun i => hh i.val i.isLt
  · exact fun hh i hi => congrFun hh ⟨i,hi⟩

abbrev LocalAlg (n : ℕ) (f : S) (a : ℂ) := R n ⧸ fixedIdeal n f a

theorem dimension {f : S} (hf : f ≠ 0) {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    Module.Finite ℂ (LocalAlg n f a) ∧
      Module.finrank ℂ (LocalAlg n f a) = f.order.toNat := by
  let e : LocalAlg n f a ≃ₗ[ℂ] Fin f.order.toNat → ℂ :=
    (Submodule.quotEquivOfEq _ _ (ker_slice hf ha n)).trans
      ((slice n _).quotKerEquivOfSurjective (slice_surj n _))
  exact ⟨Module.Finite.equiv e.symm, by simpa [Module.finrank_pi] using e.finrank_eq⟩

abbrev Space (n : ℕ) := ℂ × (Fin n → ℂ)

def extend (n : ℕ) (f : Fn) (a : ℂ) : Space n → Space n :=
  fun p => (f p.1, a • p.2)

def runSpace {n : ℕ} (L : Bool → Space n → Space n) : Word → Space n → Space n
  | [] => id
  | c :: w => L c ∘ runSpace L w

def letters (n : ℕ) (L : Bool → Fn) (c : Bool) : Space n → Space n := extend n (L c) 2

theorem acts (n : ℕ) (L : Bool → Fn) (w : Word) :
    runSpace (letters n L) w = extend n (wordFun L w) (2^w.length) := by
  induction w with
  | nil => funext p; simp [runSpace,extend,wordFun]
  | cons c w ih =>
    rw [runSpace,ih]
    funext p
    simp [extend,letters,wordFun,pow_succ',mul_smul]

theorem fixed_equations (n : ℕ) (L : Bool → Fn) (w : Word) :
    runSpace (letters n L) w - id =
      extend n (wordFun L w - id) (2^w.length - 1) := by
  rw [acts]
  funext p
  simp [extend,sub_smul]
  rfl

theorem transverse_ne {w : Word} (hw : w ≠ []) : (2:ℂ)^w.length - 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  have hn : (1:ℕ) < 2 ^ w.length :=
    one_lt_pow₀ (by decide) (List.length_pos_iff.mpr hw).ne'
  exact_mod_cast hn.ne'

theorem analytic_extend (n : ℕ) {f : Fn} (hf : Anal f) (a : ℂ) :
    AnalyticAt ℂ (extend n f a) 0 :=
  (AnalyticAt.comp (f := fun p : Space n => p.1) (g := f) hf analyticAt_fst).prod
    ((analyticAt_const (v := a)).smul analyticAt_snd)

def Invertible {n : ℕ} (F : Space n → Space n) : Prop :=
  ∃ G : Space n → Space n, AnalyticAt ℂ G 0 ∧
    (∀ᶠ p in 𝓝 0, G (F p) = p) ∧ (∀ᶠ p in 𝓝 0, F (G p) = p)

theorem invertible_extend (n : ℕ) {f : Fn} (hf : LocalInverse f) :
    Invertible (extend n f 2) := by
  obtain ⟨g,hg,hgf,hfg⟩ := hf
  have ht : Tendsto (fun p : Space n => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
  refine ⟨extend n g 2⁻¹,analytic_extend n hg _,?_,?_⟩
  · filter_upwards [ht.eventually hgf] with p hp
    simp [extend,hp,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · filter_upwards [ht.eventually hfg] with p hp
    simp [extend,hp,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

/-- Formal local quotient by the coordinate displacements of the composition,
as computed in `fixed_equations`. -/
abbrev QuotientAtZero (n : ℕ) (L : Bool → Fn) (w : Word) :=
  LocalAlg n (tay (wordFun L w - id)) (2^w.length - 1)

theorem multiplicity (n : ℕ) {L : Bool → Fn} {w : Word} (hw : w ≠ [])
    (ha : Anal (wordFun L w)) (hf : analyticOrderAt (wordFun L w - id) 0 < ⊤) :
    Module.Finite ℂ (QuotientAtZero n L w) ∧
      Module.finrank ℂ (QuotientAtZero n L w) = analyticOrderNatAt (wordFun L w - id) 0 := by
  unfold analyticOrderNatAt
  rw [tay_order (ha.sub analyticAt_id)] at hf ⊢
  exact dimension (order_finite_iff_ne_zero.mp hf) (transverse_ne hw) n

def maximum (n : ℕ) (L : Bool → Fn) (k : ℕ) :=
  (List.finite_length_eq Bool k).toFinset.sup
    (fun w => Module.finrank ℂ (QuotientAtZero n L w))

theorem higher_1992_5 (n : ℕ) (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) :
    ∃ L : Bool → Fn,
      (∀ a, AnalyticAt ℂ (letters n L a) 0 ∧ letters n L a 0 = 0 ∧
        Invertible (letters n L a)) ∧
      (∀ w : Word, w ≠ [] → AnalyticAt ℂ (runSpace (letters n L) w) 0 ∧
        runSpace (letters n L) w 0 = 0 ∧ Module.Finite ℂ (QuotientAtZero n L w)) ∧
      ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ j, 0 < N j) ∧
        Tendsto (fun j => (maximum n L (N j) : ℝ) / (1 + A (N j))) atTop atTop := by
  obtain ⟨L,hL,hW,N,hN,hpos,ht⟩ := analytic_1992_5 A hA
  refine ⟨L,?_,?_,N,hN,hpos,?_⟩
  · intro a
    obtain ⟨ha,hz,_,hi⟩ := hL a
    exact ⟨analytic_extend n ha _,by simp [letters,extend,hz],invertible_extend n hi⟩
  · intro w hw
    obtain ⟨ha,hz,hf⟩ := hW w hw
    rw [acts]
    exact ⟨analytic_extend n ha _,by simp [extend,hz],(multiplicity n hw ha hf).1⟩
  · have he : ∀ j, maximum n L (N j) = maxAnalytic L (N j) := by
      intro j
      apply Finset.sup_congr rfl
      intro w hw
      have hw' : w ≠ [] := List.length_pos_iff.mp
        ((show w.length = N j from (List.finite_length_eq Bool (N j)).mem_toFinset.mp hw).symm
          ▸ hpos j)
      exact (multiplicity n hw' (hW w hw').1 (hW w hw').2.2).2
    simpa only [he] using ht

#print axioms fixed_equations
#print axioms multiplicity
#print axioms higher_1992_5
end ArnoldGerms.Higher
