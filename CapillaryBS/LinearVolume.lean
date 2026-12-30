import CapillaryBS.LinearHessian

/-! # The volume of the varied hypersurface and its first two derivatives -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

def vol (R : ℝ) (u : E n → ℝ) : ℝ :=
  (∫ x in disk n R, u x * (Hess u x).det) / (n+1:ℝ)

def vol' (R : ℝ) (u v : E n → ℝ) : ℝ :=
  ∫ x in disk n R, v x * (Hess u x).det

def vol'' (R : ℝ) (v : E n → ℝ) : ℝ :=
  ∫ x in disk n R, v x * ((n:ℝ) * mixedVariation n (model R) (model R) v x)

theorem volume_formula (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hp : Positive R u) :
    volume.real (solid R u : Set (E (n+1))) = vol R u := by
  have he : Fin.cons (solid R u) (fun _ : Fin n => solid R u) =
      fun _ : Fin (n+1) => solid R u := by
    funext i
    cases i using Fin.cases <;> simp
  rw [vol, ← first_variation hn hR hu hu hp, he, ConvexBody.mixedVolume_const (by omega)]
  exact (mul_div_cancel_left₀ _ (by positivity)).symm

theorem vol_pos (hn : 0 < n) (hR : 0 < R) :
    0 < vol R (model (n:=n) R) := by
  apply div_pos _ (by positivity)
  simpa only [pairing,area,mixedHess,md_top] using pairing_pos hn hR (model_cap n R)
    (model_cap n R) (model_positive n hR) (model_positive n hR) (le_refl n)

/-- In the first variation the two integrals agree by the symmetry of the
mixed volume. The boundary term vanishes by the Robin condition. -/
theorem integrate_by_parts (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hp : Positive R u)
    (hv : C2 R v) (hr : Robin R v) :
    (∫ x in disk n R, v x * (Hess u x).det +
      u x * ((n:ℝ) * mixedVariation n u (model R) v x)) =
      (n+1:ℝ) * vol' R u v := by
  have he : (∫ x in disk n R, u x * mixedVariation n u (model R) v x) = vol' R u v := by
    simpa only [integralPair,mixedHess,md_top,vol'] using
      (DiskSpace.signed_pair hR hn le_rfl hu hp (model_cap n R) hv hr).1
  have hd : ContinuousOn (fun x => (Hess u x).det) (disk n R) := by
    simpa only [md_top] using md_cont hu.reg.Hess_cont hu.reg.Hess_cont n
  have hm := DiskSpace.variation_cont hn n hu.reg (model_cap n R).reg hv
  rw [integral_add]
  case hf => exact (hv.cont.mul hd).integrableOn_compact (disk_compact n R)
  case hg => exact (hu.reg.cont.mul (continuousOn_const.mul hm)).integrableOn_compact (disk_compact n R)
  simp_rw [mul_left_comm (u _) (n:ℝ)]
  rw [integral_const_mul,he,vol']
  ring

theorem vol_deriv (hn : 0 < n) (hR : 0 < R) (hu : C2 R u) (hv : C2 R v)
    (hr : Robin R v) {t : ℝ} (ht : Cap R (u + t • v)) (hp : Positive R (u + t • v)) :
    HasDerivAt (fun s : ℝ => vol R (u + s • v)) (vol' R (u + t • v) v) t := by
  let F (s : ℝ) (x : E n) := (u + s • v) x * (Hess (u + s • v) x).det
  let G (s : ℝ) (x : E n) := v x * (Hess (u + s • v) x).det +
    (u + s • v) x * ((n:ℝ) * mixedVariation n (u + s • v) (model R) v x)
  have hc : ContinuousOn (fun p : ℝ × E n => (u + p.1 • v) p.2) (univ ×ˢ disk n R) :=
    (lift_cont hu.cont).add (continuous_fst.continuousOn.mul (lift_cont hv.cont))
  have hd := det_cont hu hv
  have hF : ContinuousOn F.uncurry (univ ×ˢ disk n R) := hc.mul hd
  have hG : ContinuousOn G.uncurry (univ ×ˢ disk n R) :=
    ((lift_cont hv.cont).mul hd).add (hc.mul (continuousOn_const.mul (variation_cont hn hu hv)))
  have he (s : ℝ) (_ : s ∈ univ) (x : E n) (hx : x ∈ disk n R) :
      HasDerivAt (fun r : ℝ => F r x) (G s x) s := by
    have hh : HasDerivAt (fun r : ℝ => (u + r • v) x) (v x) s := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
        (((hasDerivAt_id' s).mul_const (v x)).const_add (u x))
    exact hh.fun_mul (det_deriv hu hv hx s)
  have H := (integral_deriv (a:=t) univ_mem hF hG he).div_const (n+1:ℝ)
  have hi : (∫ x in disk n R, G t x) = (n+1:ℝ) * vol' R (u + t • v) v :=
    integrate_by_parts hn hR ht hp hv hr
  rw [hi,mul_div_cancel_left₀ _ (by positivity)] at H
  exact H

theorem vol_second (hn : 0 < n) (hv : C2 R v) :
    HasDerivAt (fun t : ℝ => vol' R (model R + t • v) v) (vol'' R v) 0 := by
  let F (t : ℝ) (x : E n) := v x * (Hess (model R + t • v) x).det
  let G (t : ℝ) (x : E n) := v x * ((n:ℝ) * mixedVariation n (model R + t • v) (model R) v x)
  have hu := (model_cap n R).reg
  have hF : ContinuousOn F.uncurry (univ ×ˢ disk n R) := (lift_cont hv.cont).mul (det_cont hu hv)
  have hG : ContinuousOn G.uncurry (univ ×ˢ disk n R) :=
    (lift_cont hv.cont).mul (continuousOn_const.mul (variation_cont hn hu hv))
  have he (s : ℝ) (_ : s ∈ univ) (x : E n) (hx : x ∈ disk n R) :
      HasDerivAt (fun r : ℝ => F r x) (G s x) s :=
    (det_deriv hu hv hx s).const_mul (v x)
  simpa only [F,G,zero_smul,add_zero,vol',vol''] using
    integral_deriv (a:=0) univ_mem hF hG he

end CapillaryBS.Linear
