import GeneralTubeAll
import GeneralTubeRadial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Polynomial integration over the latitude of a sphere of even dimension. -/
noncomputable section
namespace Arnold1987
open MeasureTheory Set Metric MvPolynomial
open scoped RealInnerProductSpace
variable {d : ℕ}

/-- A homogeneous primitive of (u²-x²)^h x^k, valid also over polynomial rings. -/
def latitudePrim {R : Type} [CommRing R] (embed : ℝ → R) (u x : R) : ℕ → ℕ → R
  | 0, k => x^(k+1) * embed ((k:ℝ)+1)⁻¹
  | h+1, k => u^2 * latitudePrim embed u x h k - latitudePrim embed u x h (k+2)

/-- The four variables are the normalized first length, the normalized offset, the
auxiliary axial coordinate and the auxiliary transverse inner product. -/
def polyAll (h : ℕ) : Poly4 :=
  let u : Poly4 := X 0 * X 2 + X 3
  let R : Poly4 := X 0 * (1+u)
  let D : Poly4 := X 1 + X 2 - X 0 * u
  (1+u) * (latitudePrim C R D h 0 - latitudePrim C R (-R) h 0)

def reducedAll (h : ℕ) (e a t : ℝ) (b : Transverse d) :=
  radialFactor h * ((∫ w, polySlice (polyAll h) e a t b w) -
    ∫ w, polySlice (polyAll h) e (-a) t b w)

lemma eval_latitudePrim (w : Fin 4 → ℝ) (u x : Poly4) (h k : ℕ) :
    eval w (latitudePrim C u x h k) = latitudePrim id (eval w u) (eval w x) h k := by
  induction h generalizing k with
  | zero => simp [latitudePrim]
  | succ h ih => simp only [latitudePrim, map_sub, map_mul, map_pow, ih]

lemma latitudePrim_cont {E : Type} [TopologicalSpace E] {u x : E → ℝ}
    (hu : Continuous u) (hx : Continuous x) (h k : ℕ) :
    Continuous (fun w => latitudePrim id (u w) (x w) h k) := by
  induction h generalizing k with
  | zero => simp only [latitudePrim, id_eq]; fun_prop
  | succ h ih =>
    simp only [latitudePrim]
    exact ((hu.pow 2).mul (ih k)).sub (ih (k+2))

lemma latitudePrim_scale (a r v : ℝ) (h k : ℕ) :
    latitudePrim id (a*r) (a*v) h k = a^(2*h+k+1) * latitudePrim id r v h k := by
  induction h generalizing k with
  | zero => simp [latitudePrim, mul_pow, mul_assoc]
  | succ h ih =>
    rw [latitudePrim, ih, ih, latitudePrim, show 2*(h+1)+k+1=2+(2*h+k+1) by omega,
      show 2*h+(k+2)+1=2+(2*h+k+1) by omega, pow_add]
    ring

lemma latitudePrim_neg (r v : ℝ) (h k : ℕ) :
    latitudePrim id (-r) v h k = latitudePrim id r v h k := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih => simp only [latitudePrim, neg_sq, ih]

lemma latitudePrim_eq (r x y : ℝ) (h k : ℕ) :
    (∫ v in x..y, (r^2-v^2)^h * v^k) =
      latitudePrim id r y h k - latitudePrim id r x h k := by
  induction h generalizing k with
  | zero =>
    simp only [latitudePrim, id_eq, pow_zero, one_mul, integral_pow, div_eq_mul_inv, sub_mul]
  | succ h ih =>
    rw [latitudePrim, latitudePrim, sub_sub_sub_comm, ← mul_sub, ← ih, ← ih,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro v _
      simp only [pow_succ]
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end Arnold1987
