import TubeIdentities
import TubeSeparate
import GeneralTubeNonzero
import GeneralTubeStrict

/-! Continuation of identities from open chambers. The separation argument
uses values of polynomial numerators at a = 0 and two genuine central cuts.
It therefore needs no derivative bounds on a limiting family of small caps. -/
noncomputable section
namespace Arnold1987.AllDims
open MeasureTheory MvPolynomial Filter Topology
variable {h d : ℕ} {e : ℝ}

lemma Caps.symm (P : Caps h d e) (hd : 0 < d) (he : 0 < e) (he1 : e < 1)
    (a t : ℝ) (ha : 0 < a) (ha' : a < 1) :
    value P.M P.T e a t + value P.M P.T e a (-t) = mass h d e a := by
  obtain ⟨b,hb⟩ := unitB hd ha.le ha'.le
  have hw := norm_unit h a b hb
  have ha'' := a_unit h a ha.le b hb
  have hw' : 0 < normAll a (0 : Transverse (h+1)) b := by rw [hw]; norm_num
  have h₁ := P.cut he he1 a _ b t hw' (by rwa [ha''])
  have h₂ := upper_reductionAll he he1 a _ b t hw' (by rwa [ha''])
  rw [← P.eval_value he _ _ _ (by rw [norm_neg]; exact unitAll _ _ _ hw')] at h₂
  rw [ha'',hw,div_one] at h₁ h₂
  rw [← h₁, ← h₂, ← mul_add,cut_complement _ he he1 _ _ ha,mass]

lemma Caps.total (P : Caps h d e) (hd : 0 < d) (he : 0 < e) (he1 : e < 1) :
    ∀ a t, P.T a t - P.T (-a) t = mass h d e a := by
  apply (P.tp.sub P.tp.fa).ident (mass_poly h d e) (1/2) 3
  have h₁ : ∀ᶠ x : ℝ × ℝ in 𝓝 ((1:ℝ)/2,3), 0 < x.1 ∧ x.1 < 1 ∧ 2 < x.2 :=
    ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_const continuous_snd))).mem_nhds (by norm_num)
  filter_upwards [h₁] with x hx
  obtain ⟨h0,h1,h2⟩ := hx
  have eq := P.symm hd he he1 x.1 x.2 h0 h1
  unfold value part at eq
  split_ifs at eq <;> linarith

lemma Caps.symT (P : Caps h d e) (hd : 0 < d) (he : 0 < e) (he1 : e < 1) :
    ∀ a t, P.T (-a) (-t) = -P.T a t := by
  apply P.tp.fa.ft.ident P.tp.neg ((1+e)/2) 0
  have h₁ : ∀ᶠ x : ℝ × ℝ in 𝓝 ((1+e)/2,0), 0 < x.1 ∧ x.1 < 1 ∧
      e < x.1+x.2 ∧ e < x.1-x.2 :=
    ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
        (isOpen_lt continuous_const (continuous_fst.sub continuous_snd))))).mem_nhds
        (by simp only [Set.mem_inter_iff,Set.mem_setOf_eq]; constructor <;> [linarith; exact ⟨by linarith, by linarith, by linarith⟩])
  filter_upwards [h₁] with x hx
  obtain ⟨h0,h1,h2,h3⟩ := hx
  have eq := P.symm hd he he1 x.1 x.2 h0 h1
  have eq' := P.total hd he he1 x.1 (-x.2)
  unfold value part at eq
  split_ifs at eq <;> linarith

lemma Caps.high (P : Caps h d e) (hd : 0 < d) (he : 0 < e) (he1 : e < 1) :
    ∀ a t, P.T a t - P.M (-a) t = mass h d e a - P.M a (-t) := by
  apply (P.tp.sub P.mp.fa).ident ((mass_poly h d e).sub P.mp.ft) ((1+e)/2) ((1+e)/2)
  have h₁ : ∀ᶠ x : ℝ × ℝ in 𝓝 ((1+e)/2,(1+e)/2), 0 < x.1 ∧ x.1 < 1 ∧
      e < x.1+x.2 ∧ -e < x.1-x.2 ∧ x.1-x.2 < e :=
    ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
        ((isOpen_lt continuous_const (continuous_fst.sub continuous_snd)).inter
          (isOpen_lt (continuous_fst.sub continuous_snd) continuous_const))))).mem_nhds
      (by exact ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩)
  filter_upwards [h₁] with x hx
  obtain ⟨h0,h1,h2,h3,h4⟩ := hx
  have eq := P.symm hd he he1 x.1 x.2 h0 h1
  unfold value part at eq
  split_ifs at eq <;> linarith

lemma Caps.central (P : Caps h d e) (hd : 0 < d) (he : 0 < e) (he1 : e < 1) :
    0 < P.M (e/4) (-(e/4)) - P.M (-(e/4)) (-(e/4)) ∧
    P.M (e/4) (-(e/4)) - P.M (-(e/4)) (-(e/4)) < P.M (e/4) (e/4) - P.M (-(e/4)) (e/4) ∧
    P.M (e/4) (e/4) - P.M (-(e/4)) (e/4) < mass h d e (e/4) := by
  obtain ⟨b,hb⟩ := unitB hd (a:=e/4) (by linarith) (by linarith)
  have hw := norm_unit h _ b hb
  have ha := a_unit h _ (by linarith) b hb
  have hw' : 0 < normAll (e/4) (0 : Transverse (h+1)) b := by rw [hw]; norm_num
  have key (t : ℝ) (h₁ : -(e/4) ≤ t) (h₂ : t ≤ e/4) :
      P.M (e/4) t - P.M (-(e/4)) t =
      (e/4)^(2*h+1) * cutAll e (e/4) (0 : Transverse (h+1)) b t := by
    have heq := P.cut he he1 _ _ _ t hw' (by rw [ha]; linarith)
    rw [ha,hw,div_one] at heq
    rw [heq,value]
    unfold part
    split_ifs <;> first | rfl | linarith
  obtain ⟨hc,hs,hu⟩ := cut_triple h he he1 b hb
  rw [key _ le_rfl (by linarith),key _ (by linarith) le_rfl, mass]
  have hp : 0 < (e/4)^(2*h+1) := by positivity
  exact ⟨mul_pos hp hc,mul_lt_mul_of_pos_left hs hp,mul_lt_mul_of_pos_left hu hp⟩

lemma Caps.distinct (P : Caps h d e) (hd : 0 < d) (he : 0 < e) (he1 : e < 1) :
    ∀ i j, i ≠ j → ∃ a t, rows P.M P.T (mass h d e) i a t ≠ rows P.M P.T (mass h d e) j a t := by
  obtain ⟨b,hb⟩ := unitB hd (a:=0) le_rfl (by norm_num)
  have hb' : ‖b‖ = 1 := by nlinarith [norm_nonneg b]
  have hx := cap_zero_ne h he he1 b hb'
  have hy := cap_e_ne h he he1 b hb'
  have ht := P.symT hd he he1 0 0
  rw [neg_zero] at ht
  obtain ⟨hr,hs,hu⟩ := P.central hd he he1
  refine rows_separate _ _ _ _ ?_ ?_ ?_ ?_ (by linarith) ?_ ?_ hr hs hu
  · simp [mass]
  · rwa [P.mid _ _ b hb (by linarith) (by linarith)]
  · rw [P.mid _ _ b hb (by linarith) (by linarith),noCap _ he _ _ _ (by linarith),mul_zero]
  · rwa [P.mid _ _ b hb (by linarith) (by linarith)]
  · rwa [P.full _ _ b hb (by linarith)]
  · simpa only [neg_zero] using P.symT hd he he1 0 e

lemma Caps.row_poly (P : Caps h d e) (i : Fin 14) :
    IsPoly (rows P.M P.T (mass h d e) i) := by
  have c := mass_poly h d e
  fin_cases i
  · exact P.mp
  · exact P.mp.ft
  · exact P.mp.fa.neg
  · exact P.mp.fa.ft.neg
  · exact c.sub P.mp
  · exact c.sub P.mp.ft
  · exact c.add P.mp.fa
  · exact c.add P.mp.fa.ft
  · exact P.tp
  · exact P.tp.ft
  · exact P.mp.sub P.mp.fa
  · exact P.mp.ft.sub P.mp.fa.ft
  · exact IsPoly.zero
  · exact c

#print axioms Caps.distinct
end Arnold1987.AllDims
