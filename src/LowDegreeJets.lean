import LowDegree
open Real Set Function Filter Topology
open scoped ContDiff
noncomputable section
namespace ArnoldHyper

/-! Continuity in the compact-open smooth topology for real-power interpolation. -/
variable {S : Type} [TopologicalSpace S] {f g : S → ℝ → ℝ}

/-- The family is smooth in its angle variable and all jets depend continuously
on the point of the parameter space and the angle. -/
structure Jets (f : S → ℝ → ℝ) : Prop where
  sm : ∀ s, ContDiff ℝ ∞ (f s)
  ct : ∀ n : ℕ, Continuous (fun v : S × ℝ => deriv^[n] (f v.1) v.2)

theorem Jets.d (hf : Jets f) : Jets (fun s => deriv (f s)) :=
  ⟨fun s => (contDiff_infty_iff_deriv.mp (hf.sm s)).2,
    fun n => hf.ct (n+1)⟩

theorem Jets.const {a : S → ℝ} (ha : Continuous a) : Jets (fun s _ => a s) := by
  refine ⟨fun _ => contDiff_const, ?_⟩
  intro n
  cases n with
  | zero => exact ha.comp continuous_fst
  | succ n =>
    have h : ∀ s, deriv (fun _ : ℝ => a s) = fun _ => 0 :=
      fun s => funext (fun x => deriv_const x (a s))
    simp only [iterate_succ_apply, h]
    exact ((ContDiff.iterate_deriv n
      (show ContDiff ℝ ∞ (fun _ : ℝ => (0:ℝ)) from contDiff_const)).continuous).comp continuous_snd

theorem iter_add {F G : ℝ → ℝ} (h : ContDiff ℝ ∞ F) (k : ContDiff ℝ ∞ G) (n : ℕ) :
    deriv^[n] (fun x => F x + G x) = fun x => deriv^[n] F x + deriv^[n] G x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    ext x
    rw [iterate_succ_apply', iterate_succ_apply']
    exact ((diff (h.iterate_deriv n) x).fun_add (diff (k.iterate_deriv n) x)).deriv

theorem Jets.add (hf : Jets f) (hg : Jets g) : Jets (fun s x => f s x + g s x) := by
  refine ⟨fun s => (hf.sm s).add (hg.sm s), ?_⟩
  intro n
  simp_rw [fun s => iter_add (hf.sm s) (hg.sm s) n]
  exact (hf.ct n).add (hg.ct n)

theorem Jets.mul (hf : Jets f) (hg : Jets g) : Jets (fun s x => f s x * g s x) := by
  refine ⟨fun s => (hf.sm s).mul (hg.sm s), ?_⟩
  intro n
  induction n generalizing f g with
  | zero => exact (hf.ct 0).mul (hg.ct 0)
  | succ n ih =>
    have hd (s : S) : deriv (fun x => f s x * g s x) =
        fun x => deriv (f s) x * g s x + f s x * deriv (g s) x :=
      funext fun x => ((diff (hf.sm s) x).fun_mul (diff (hg.sm s) x)).deriv
    have hu (s : S) : ContDiff ℝ ∞ (fun x => deriv (f s) x * g s x) :=
      (hf.d.sm s).mul (hg.sm s)
    have hv (s : S) : ContDiff ℝ ∞ (fun x => f s x * deriv (g s) x) :=
      (hf.sm s).mul (hg.d.sm s)
    simp_rw [iterate_succ_apply, hd, fun s => iter_add (hu s) (hv s) n]
    exact (ih hf.d hg).add (ih hf hg.d)

theorem Jets.power (hf : Jets f) (hp : ∀ s x, 0 < f s x) (p : ℝ) :
    Jets (fun s x => f s x ^ p) := by
  refine ⟨fun s => (hf.sm s).rpow_const_of_ne (fun x => (hp s x).ne'), ?_⟩
  intro n
  have aux (n : ℕ) {g : S → ℝ → ℝ} (h : Jets g) (hp' : ℝ) :
      Continuous (fun v : S × ℝ => deriv^[n] (fun x => g v.1 x * f v.1 x ^ hp') v.2) := by
    induction n generalizing g hp' with
    | zero =>
      exact (h.ct 0).mul ((show Continuous (fun v : S × ℝ => f v.1 v.2) from hf.ct 0).rpow_const
        (fun v => Or.inl (hp v.1 v.2).ne'))
    | succ n hn =>
      have hd' (s : S) : deriv (fun x => g s x * f s x ^ hp') =
          fun x => deriv (g s) x * f s x ^ hp' +
          (g s x * (deriv (f s) x * hp')) * f s x ^ (hp'-1) := by
        ext x
        rw [((diff (h.sm s) x).fun_mul
          ((diff (hf.sm s) x).rpow_const (p:=hp') (Or.inl (hp s x).ne'))).deriv]
        ring
      have hg := h.mul (hf.d.mul (Jets.const (a:=fun _ => hp') continuous_const))
      have hu (s : S) : ContDiff ℝ ∞ (fun x => deriv (g s) x * f s x ^ hp') :=
        (h.d.sm s).mul ((hf.sm s).rpow_const_of_ne (fun x => (hp s x).ne'))
      have hv (s : S) : ContDiff ℝ ∞ (fun x =>
          (g s x * (deriv (f s) x * hp')) * f s x ^ (hp'-1)) :=
        (hg.sm s).mul ((hf.sm s).rpow_const_of_ne (fun x => (hp s x).ne'))
      simp_rw [iterate_succ_apply, hd', fun s => iter_add (hu s) (hv s) n]
      exact (hn h.d hp').add
        (hn hg (hp'-1))
  simpa only [one_mul] using aux n (Jets.const (a:=fun _ => 1) continuous_const) p

theorem Jets.intoSpace {D : ℝ} {a : S → Space D}
    (h : Jets (fun s => (a s).fn)) : Continuous a := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact h.ct n

end ArnoldHyper
