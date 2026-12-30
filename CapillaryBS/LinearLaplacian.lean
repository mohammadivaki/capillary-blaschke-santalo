import CapillaryBS.LinearCap
import CapillaryLp.TraceSpherical

/-! # The centro-affine and round Laplacians in the affine chart -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

variable {Φ : E (n+1) → ℝ}
open TraceEstimate

/-- With affine support U, the centro-affine metric is D²U/U. The matrix below
is U times the covariant Hessian for the conjugate connection in this chart. -/
def scaledHessian (R : ℝ) (f : E n → ℝ) (x : E n) : Mat n :=
  let U := model (n:=n) R
  let D := fderivWithin ℝ f (disk n R)
  let H := fderivWithin ℝ D (disk n R)
  Matrix.of fun i j =>
    U x * H x (e i) (e j) + fderiv ℝ U x (e i) * D x (e j) +
      fderiv ℝ U x (e j) * D x (e i)

/-- The trace with respect to the centro-affine metric on the translated unit sphere. -/
def centroLaplacian (θ : ℝ) (Φ : E (n+1) → ℝ) (q : E (n+1)) : ℝ :=
  let R := Real.tan θ
  let x := coordinates R q
  tr (Hess (model R) x) (scaledHessian R (Wide.pull θ Φ) x)

theorem scaledHessian_eq (hR : 0 < R) (hf : C2 R f) (he : EqOn f u (disk n R))
    (hx : x ∈ disk n R) :
    scaledHessian R u x = Hess (model R * f) x - f x • Hess (model R) x := by
  have hh : EqOn (fderiv ℝ f) (fderivWithin ℝ u (disk n R)) (disk n R) :=
    fun _ hy => (Wide.disk_fderivWithin_eq hR hy (hf.diff hy) he).symm
  ext i j
  simp only [scaledHessian,Matrix.of_apply,Wide.disk_fderivWithin_eq hR hx (hf.diffD hx) hh,
    ← hh hx,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Hess_apply]
  have hp := D2_mul ((model_cap n R).reg x hx) (hf x hx) (e i) (e j)
  change D2 (model R * f) x (e i) (e j) = _ at hp
  rw [hp]
  unfold D2
  ring

theorem laplace_eq (hn : 0 < n) (hθ : Acute θ) (hf : C2 (Real.tan θ) f)
    (he : EqOn f (Wide.pull θ Φ) (disk n (Real.tan θ)))
    (hx : x ∈ disk n (Real.tan θ)) :
    centroLaplacian θ Φ (zeta (Real.tan θ) x) =
      sigma 1 (model (Real.tan θ) * f) x - n * f x := by
  simp only [centroLaplacian,coordinates_zeta,scaledHessian_eq hθ.tan_pos hf he hx,
    Hess_model,map_sub,map_smul,smul_eq_mul,tr_Hess hn]
  rw [← tr_Hess hn w, tr_self hn (Hess_w_pos x)]
  ring

/-- For ψ = ℓ f, the identity on p. 11 relates the two Laplacians. -/
theorem round_identity (hn : 0 < n) (hθ : Acute θ) (hf : C2 (Real.tan θ) f)
    (he : EqOn f (Wide.pull θ Φ) (disk n (Real.tan θ)))
    (hx : x ∈ disk n (Real.tan θ)) :
    centroLaplacian θ Φ (zeta (Real.tan θ) x) + n * f x =
      laplace (fun y => ell (Real.tan θ) y * f y) x + n * (ell (Real.tan θ) x * f x) := by
  have hψ : (fun y => ell (Real.tan θ) y * f y) = support (model (Real.tan θ) * f) := by
    funext y
    simp only [ell,support,Pi.mul_apply]
    ring
  rw [laplace_eq hn hθ hf he hx, hψ, laplace_support hn (psi_reg hf x hx)]
  simp only [support,ell,Pi.mul_apply]
  ring

theorem trace_density (hn : 0 < n) (R : ℝ) (v : E n → ℝ) (x : E n) :
    (Hess w x).det * sigma 1 v x = (n:ℝ) * mixedVariation n (model R) (model R) v x := by
  have hs : slot n (Hess w x) (Hess w x) (Hess v x) =
      slot 1 (Hess w x) (Hess w x) (Hess v x) := by
    rw [slot_apply hn,slot_apply hn,copies_self,copies_self]
  rw [← tr_Hess hn, tr_eq hn, mixedVariation, Hess_model, hs, slot_one hn,
    mul_div_cancel₀ _ (Hess_w_pos x).det_pos.ne']

end CapillaryBS.Linear
