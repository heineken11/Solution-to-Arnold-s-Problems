import LowJetProduct
import HyperFamily
open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace ArnoldHyper
variable {S : Type} [TopologicalSpace S] {f g : S → ℝ → ℝ} {a : S → ℝ}

theorem Jets.secants (hf : Jets f) (ha : Continuous a) :
    Jets (fun s => secant (f s) (a s) 0) := by
  refine ⟨fun s => secant_smooth (hf.sm s) _ _, ?_⟩
  intro n
  have he (s : S) (k : ℕ) : deriv^[k] (secant (f s) (a s) 0) = secant (f s) (a s) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',ih]; exact funext fun _ => (secant_step (hf.sm s) _ _ _).deriv
  simp_rw [he]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun p : S × ℝ => fun t : ℝ => t^n *
      deriv^[n+1] (f p.1) (a p.1+t*(p.2-a p.1))) ?_ _ _
  have hk : Continuous (fun p : (S × ℝ) × ℝ => a p.1.1) := ha.comp continuous_fst.fst
  exact (continuous_snd.pow n).mul ((hf.ct (n+1)).comp
    (continuous_fst.fst.prodMk (hk.add (continuous_snd.mul (continuous_fst.snd.sub hk)))))

theorem Jets.quotient_jet (hf : Jets f) (hg : Jets g) (p : S × ℝ)
    (hn : g p.1 p.2 ≠ 0) {r : S → ℝ → ℝ}
    (he : ∀ᶠ q : S × ℝ in 𝓝 p, r q.1 q.2 = f q.1 q.2 / g q.1 q.2) (n : ℕ) :
    ContinuousAt (fun q : S × ℝ => deriv^[n] (r q.1) q.2) p := by
  induction n generalizing f g r with
  | zero =>
    exact ((hf.ct 0).continuousAt.div (hg.ct 0).continuousAt hn).congr
      (show (fun q : S × ℝ => f q.1 q.2 / g q.1 q.2) =ᶠ[𝓝 p] (fun q => r q.1 q.2) from
        EventuallyEq.symm he)
  | succ n ih =>
    simp only [iterate_succ_apply]
    apply ih (r:=fun s => deriv (r s)) ((hf.d.mul hg).minus (hf.mul hg.d)) (hg.mul hg) (mul_ne_zero hn hn)
    have hc : Continuous (fun q : S × ℝ => g q.1 q.2) := hg.ct 0
    filter_upwards [hc.continuousAt.eventually_ne hn, eventually_eventually_nhds.mpr he] with q hq h
    have hh : r q.1 =ᶠ[𝓝 q.2] fun x => f q.1 x / g q.1 x :=
      (show ContinuousAt (fun x => (q.1,x)) q.2 from
        (continuous_const.prodMk continuous_id).continuousAt).eventually h
    rw [hh.deriv_eq, ((diff (hf.sm q.1) q.2).fun_div (diff (hg.sm q.1) q.2) hq).deriv, sq]

end ArnoldHyper
