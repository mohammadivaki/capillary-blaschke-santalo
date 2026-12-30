import CapillaryBS.LinearCalculus
import CapillaryLp.SignedPair
import CapillaryLp.MdDeriv

/-! # The capillary variation and the derivative of the area density -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

open scoped Matrix.Norms.Elementwise

def Neumann (R : ℝ) (f : E n → ℝ) : Prop :=
  ∀ x, ‖x‖ = R → fderiv ℝ f x x = 0

theorem psi_reg (hf : C2 R f) : C2 R (model R * f) :=
  fun x hx => ((model_cap n R).reg x hx).mul (hf x hx)

theorem psi_robin (hf : C2 R f) (hb : Neumann R f) : Robin R (model R * f) := by
  intro x hx
  have hd : x ∈ disk n R := by simp [disk,hx]
  rw [fderiv_mul ((model_cap n R).reg.diff hd) (hf.diff hd)]
  simp [(model_cap n R).robin x hx, hb x hx, mul_comm]

theorem norm_eq {x y : E n} (he : ∀ i, |x i| = |y i|) : ‖x‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,he]

theorem variation_unconditional (he : Unconditional R f) (t : ℝ) :
    Unconditional R (model R + t • (model R * f)) := by
  intro x hx y hy he'
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,he _ hx _ hy he',model,w,real_inner_self_eq_norm_sq,norm_eq he']

theorem variation_cap (hR : 0 < R) (hf : C2 R f) (hb : Neumann R f) :
    ∀ᶠ t : ℝ in 𝓝 0, Cap R (model R + t • (model R * f)) ∧
      Positive R (model R + t • (model R * f)) :=
  (model_cap n R).vary (model_positive n hR) (psi_reg hf) (psi_robin hf hb)

theorem hess_variation (hu : C2 R u) (hv : C2 R v) (hx : x ∈ disk n R) (t : ℝ) :
    Hess (u + t • v) x = Hess u x + t • Hess v x := by
  rw [Hess_add (hu x hx) (show ContDiffAt ℝ 2 (t • v) x from
    (hv x hx).const_smul t), Hess_smul (hv x hx)]

theorem det_deriv (hu : C2 R u) (hv : C2 R v) (hx : x ∈ disk n R) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Hess (u + s • v) x).det)
      ((n:ℝ) * mixedVariation n (u + t • v) (model R) v x) t := by
  have he : HasDerivAt (fun s : ℝ => Hess (u + s • v) x) (Hess v x) t := by
    simp_rw [hess_variation hu hv hx]
    simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (Hess v x)).const_add (Hess u x))
  simpa only [md_top, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, mixedVariation]
    using md_hasDeriv (le_refl n) he (hasDerivAt_const t (Hess (model R) x))

theorem lift_cont {X : Type*} [TopologicalSpace X] {g : E n → X} {s : Set ℝ}
    (hg : ContinuousOn g (disk n R)) :
    ContinuousOn (fun p : ℝ × E n => g p.2) (s ×ˢ disk n R) :=
  hg.comp continuous_snd.continuousOn (fun _ hx => hx.2)

theorem hess_cont (hu : C2 R u) (hv : C2 R v) :
    ContinuousOn (fun p : ℝ × E n => Hess (u + p.1 • v) p.2) (univ ×ˢ disk n R) := by
  refine ((lift_cont hu.Hess_cont).add
    (continuous_fst.continuousOn.smul (lift_cont hv.Hess_cont))).congr ?_
  exact fun p hp => hess_variation hu hv hp.2 p.1

theorem det_cont (hu : C2 R u) (hv : C2 R v) :
    ContinuousOn (fun p : ℝ × E n => (Hess (u + p.1 • v) p.2).det) (univ ×ˢ disk n R) := by
  simpa only [md_top] using md_cont (hess_cont hu hv) (hess_cont hu hv) n

theorem variation_cont (hn : 0 < n) (hu : C2 R u) (hv : C2 R v) :
    ContinuousOn (fun p : ℝ × E n => mixedVariation n (u + p.1 • v) (model R) v p.2)
      (univ ×ˢ disk n R) :=
  DiskSpace.slot_cont hn n (hess_cont hu hv) (lift_cont (model_cap n R).reg.Hess_cont)
    (lift_cont hv.Hess_cont)

end CapillaryBS.Linear
