import TubeBranch
import TubeSeparate

/-! # Open chambers for the normalized cap formulas

Each numerator is obtained on an open set by independent sign choices for
the normal length and the signed offset. The two exterior chambers are used
only when the hypothesis includes all cuts. -/
noncomputable section
namespace Arnold1987.AllDims
open MvPolynomial Filter Topology
variable {e : ℝ} {M T : ℝ → ℝ → ℝ} {allCuts : Bool}

private def guardCap (e x : ℝ) : Option Bool → Prop
  | none => x < -e
  | some false => -e < x ∧ x < e
  | some true => e < x

private def chamberTerm (M T : ℝ → ℝ → ℝ) (a t : ℝ) : Option Bool → ℝ
  | none => 0
  | some false => M a t
  | some true => T a t

private lemma guard_open (i : Option Bool) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IsOpen {w | guardCap e (f w) i} := by
  rcases i with _|(_|_)
  · exact isOpen_lt hf continuous_const
  · exact (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  · exact isOpen_lt continuous_const hf

private lemma cap_eval (he : 0 < e) {a t : ℝ} {i : Option Bool}
    (hi : guardCap e (t+a) i) : part M T e a t = chamberTerm M T a t i := by
  rcases i with _|(_|_)
  · exact if_pos (show t+a < -e from hi).le
  · exact (if_neg (show -e < t+a ∧ t+a < e from hi).1.not_ge).trans
      (if_neg (show -e < t+a ∧ t+a < e from hi).2.not_ge)
  · change e < t+a at hi
    rw [part,if_neg (by linarith : ¬ t+a ≤ -e),if_pos hi.le]
    rfl

private def OpenFormula (M T : ℝ → ℝ → ℝ) (e : ℝ) (allCuts : Bool)
    (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ a₀ t₀ : ℝ, 0 < a₀ ∧ a₀ < 1 ∧
    ∀ᶠ w : ℝ × ℝ in 𝓝 (a₀,t₀), 0 < w.1 ∧
      (allCuts = true ∨ (-(e+w.1) < w.2 ∧ w.2 < e+w.1)) ∧ value M T e w.1 w.2 = F w.1 w.2

private lemma open_formula (he : 0 < e) {a t : ℝ} (i j : Option Bool)
    (ha : 0 < a) (ha' : a < 1) (ht : allCuts = true ∨ (-(e+a) < t ∧ t < e+a))
    (hi : guardCap e (t+a) i) (hj : guardCap e (t + -a) j)
    {F : ℝ → ℝ → ℝ} (h : ∀ a t, chamberTerm M T a t i - chamberTerm M T (-a) t j = F a t) :
    OpenFormula M T e allCuts F := by
  refine ⟨a,t,ha,ha',?_⟩
  have hc : IsOpen {w : ℝ × ℝ | allCuts = true ∨ (-(e+w.1) < w.2 ∧ w.2 < e+w.1)} := by
    cases allCuts
    · simp only [Bool.false_eq_true,false_or]
      exact (isOpen_lt ((continuous_const.add continuous_fst).neg) continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_const.add continuous_fst))
    · simp
  have hp := (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_fst).eventually_mem (x := (a,t)) ha
  have h₁ := (guard_open (e:=e) i (f:=fun w => w.2+w.1) (by fun_prop)).eventually_mem (x:=(a,t)) hi
  have h₂ := (guard_open (e:=e) j (f:=fun w => w.2 + -w.1) (by fun_prop)).eventually_mem (x:=(a,t)) hj
  filter_upwards [hp, hc.eventually_mem (x := (a,t)) ht, h₁, h₂] with w hw hcut h1 h2
  refine ⟨hw,hcut,?_⟩
  rw [value, cap_eval he (i:=i) (a:=w.1) (t:=w.2) h1,
    cap_eval he (i:=j) (a:=-w.1) (t:=w.2) h2, h]

set_option maxHeartbeats 1500000 in
theorem signed_chambers (he : 0 < e) (he1 : e < 1) (M T : ℝ → ℝ → ℝ) (C : ℝ → ℝ)
    (hD : ∀ a t, T a t - M (-a) t = C a - M a (-t))
    (hC : ∀ a t, T a t - T (-a) t = C a) (hneg : ∀ a, C (-a) = - C a)
    (allCuts : Bool) (i : Fin 14) (hi : allCuts = true ∨ i.val < 12) :
    ∃ σ τ a₀ t₀ : ℝ, σ^2=1 ∧ τ^2=1 ∧ 0 < a₀ ∧ a₀ < 1 ∧
      ∀ᶠ w : ℝ × ℝ in 𝓝 (a₀,t₀), 0 < w.1 ∧
        (allCuts = true ∨ (-(e+w.1) < w.2 ∧ w.2 < e+w.1)) ∧
        value M T e w.1 w.2 = σ * rows M T C i (σ*w.1) (τ*w.2) := by
  have h0 : OpenFormula M T e allCuts M := by
    apply open_formula he (a:=(e+1)/2) (t:=-(e+1)/2) (some false) none <;>
      (try simp only [guardCap,chamberTerm,sub_zero]) <;> first | intros; trivial | linarith | constructor <;> linarith |
       right; constructor <;> linarith
  have h1 : OpenFormula M T e allCuts (fun a t => C a - M a (-t)) := by
    apply open_formula he (a:=(e+1)/2) (t:=(e+1)/2) (some true) (some false) <;>
      (try simp only [guardCap,chamberTerm,hD]) <;> first | intros; trivial | linarith | constructor <;> linarith |
       right; constructor <;> linarith
  have h2 : OpenFormula M T e allCuts T := by
    apply open_formula he (a:=(e+1)/2) (t:=0) (some true) none <;>
      (try simp only [guardCap,chamberTerm,sub_zero]) <;> first | intros; trivial | linarith |
       right; constructor <;> linarith
  have h3 : OpenFormula M T e allCuts (fun a t => M a t - M (-a) t) := by
    apply open_formula he (a:=e/2) (t:=0) (some false) (some false) <;>
      (try simp only [guardCap,chamberTerm]) <;> first | intros; trivial | linarith | constructor <;> linarith |
       right; constructor <;> linarith
  have h4 (hc : allCuts = true) : OpenFormula M T e allCuts (fun _ _ => 0) := by
    apply open_formula he (a:=1/2) (t:=-2) none none <;> simp [guardCap,chamberTerm,hc] <;> linarith
  have h5 (hc : allCuts = true) : OpenFormula M T e allCuts (fun a _ => C a) := by
    apply open_formula he (a:=1/2) (t:=2) (some true) (some true) <;>
      simp [guardCap,chamberTerm,hc,hC] <;> linarith
  have go (σ τ : ℝ) (hs : σ^2 = 1) (ht : τ^2 = 1)
      (h : OpenFormula M T e allCuts (fun a t => σ * rows M T C i (σ*a) (τ*t))) :
      ∃ σ τ a₀ t₀ : ℝ, σ^2=1 ∧ τ^2=1 ∧ 0 < a₀ ∧ a₀ < 1 ∧
      ∀ᶠ w : ℝ × ℝ in 𝓝 (a₀,t₀), 0 < w.1 ∧
        (allCuts = true ∨ (-(e+w.1) < w.2 ∧ w.2 < e+w.1)) ∧
        value M T e w.1 w.2 = σ * rows M T C i (σ*w.1) (τ*w.2) := by
    obtain ⟨a,t,ha,hb,h⟩ := h
    exact ⟨σ,τ,a,t,hs,ht,ha,hb,h⟩
  fin_cases i
  · apply go 1 1 (by norm_num) (by norm_num); simpa [rows] using h0
  · apply go 1 (-1) (by norm_num) (by norm_num); simpa [rows] using h0
  · apply go (-1) 1 (by norm_num) (by norm_num); simpa [rows] using h0
  · apply go (-1) (-1) (by norm_num) (by norm_num); simpa [rows] using h0
  · apply go 1 (-1) (by norm_num) (by norm_num); simpa [rows] using h1
  · apply go 1 1 (by norm_num) (by norm_num); simpa [rows] using h1
  · apply go (-1) (-1) (by norm_num) (by norm_num); simpa [rows,hneg,sub_eq_add_neg,add_comm] using h1
  · apply go (-1) 1 (by norm_num) (by norm_num); simpa [rows,hneg,sub_eq_add_neg,add_comm] using h1
  · apply go 1 1 (by norm_num) (by norm_num); simpa [rows] using h2
  · apply go 1 (-1) (by norm_num) (by norm_num); simpa [rows] using h2
  · apply go 1 1 (by norm_num) (by norm_num); simpa [rows] using h3
  · apply go 1 (-1) (by norm_num) (by norm_num); simpa [rows] using h3
  · apply go 1 1 (by norm_num) (by norm_num); simpa [rows] using h4 (hi.resolve_right (by decide))
  · apply go 1 1 (by norm_num) (by norm_num); simpa [rows] using h5 (hi.resolve_right (by decide))

#print axioms signed_chambers
end Arnold1987.AllDims
