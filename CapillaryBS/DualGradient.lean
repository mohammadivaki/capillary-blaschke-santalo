import CapillaryBS.DualInverse
import CapillaryBS.DualJacobian

/-! # The primal gradient and the two smooth maps of Lemma 2.3 -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

theorem open_pos (d : ℕ) : IsOpen (pos d) := by
  have he : pos d = ⋂ i : Fin d, {x : E d | 0 < x i} := by ext; simp [pos]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

theorem open_sector (c : ℝ) (n : ℕ) : IsOpen (sector (n := n) c) :=
  (open_pos (n+1)).inter (isOpen_lt (continuous_const.mul continuous_norm) (z_cont n))

theorem gauge_smooth (hc : 0 < c) (h1 : c < 1) (hx : 0 < z x) :
    ContDiffAt ℝ ∞ (gaugeC c) x ∧ ContDiffAt ℝ ∞ (root c) x := by
  have hs := (z_smooth n).contDiffAt (x := x)
  have hr : ContDiffAt ℝ ∞ (root c) x :=
    ((contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ)).add (contDiffAt_const.mul (hs.pow 2))).sqrt
      (root_sq_pos hc h1 (norm_pos_z hx)).ne'
  exact ⟨((contDiffAt_const.mul (hs.abs hx.ne')).add hr).fun_div contDiffAt_const
    (sin_sq_pos hc h1).ne',hr⟩

theorem smooth_DV (hc : 0 < c) (h1 : c < 1) (hx : 0 < z x) :
    ContDiffAt ℝ ∞ (DV c) x := by
  obtain ⟨hg,hr⟩ := gauge_smooth hc h1 hx
  exact (hg.fun_div hr (root_pos hc h1 (norm_pos_z hx)).ne').smul
    (contDiffAt_id.add ((contDiffAt_const.mul hg).smul contDiffAt_const))

theorem contDiffOn_DV (hc : 0 < c) (h1 : c < 1) :
    ContDiffOn ℝ ∞ (DV c) (pos (n+1)) :=
  fun _ hx => (smooth_DV hc h1 (hx _)).contDiffWithinAt

theorem contDiffOn_F (hc : 0 < c) :
    ContDiffOn ℝ ∞ (F c) (sector (n := n) c) :=
  fun _ hy => (smooth_F c (norm_pos_z (sector_upper hc hy.2))).contDiffWithinAt

private theorem gauge_diff (hc : 0 < c) (h1 : c < 1) (hx : 0 < z x) :
    HasFDerivAt (gaugeC c)
      ((root c x)⁻¹ • innerSL ℝ (x + (c * gaugeC c x) • axial n)) x := by
  have hz := z_diff x
  have hn := norm_pos_z hx
  have hr := ((((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_mul (1-c^2)).fun_add
    ((hz.pow 2).const_mul (c^2)))).sqrt (root_sq_pos hc h1 hn).ne'
  have hg := (((hz.const_mul c).fun_add hr).mul_const (1-c^2)⁻¹)
  have hd := sin_sq_pos hc h1
  apply HasFDerivAt.congr_of_eventuallyEq _ (f := fun u => (c*z u + root c u) * (1-c^2)⁻¹)
  · filter_upwards [(z_cont n).continuousAt.eventually (lt_mem_nhds hx)] with v hv
    rw [gaugeC,abs_of_pos hv,div_eq_mul_inv]
  apply hg.congr_fderiv
  ext1 v
  simp [coord_apply,ax_inner,two_smul]
  rw [← show root c x = √((1-c^2)*‖x‖^2 + c^2 * z x^2) from rfl]
  have hroot := root_pos hc h1 hn
  field_simp
  linear_combination -2 * z v * c * gauge_relation hc h1 hx

theorem DV_grad_upper (hc : 0 < c) (h1 : c < 1) (hx : 0 < z x) :
    HasGradientAt (V c) (DV c x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := ((gauge_diff hc h1 hx).pow 2).mul_const (2:ℝ)⁻¹
  apply hd.congr_fderiv
  ext1 v
  simp [DV,InnerProductSpace.toDual_apply_apply,div_eq_mul_inv,two_smul]
  ring

theorem DV_grad (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) :
    HasGradientAt (V c) (DV c x) x :=
  DV_grad_upper hc h1 (hx _)

theorem det_DV_mul_det_F (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) :
    (fderiv ℝ (DV c) x).det * (fderiv ℝ (F c) (DV c x)).det = 1 := by
  have hy := maps_DV hc h1 hx
  have hF := (smooth_F c (norm_pos_z (sector_upper hc hy.2))).differentiableAt (by simp)
  have hD := (smooth_DV hc h1 (show 0 < z x from hx _)).differentiableAt (by simp)
  have he : F c ∘ DV c =ᶠ[𝓝 x] id := by
    filter_upwards [(open_pos (n+1)).mem_nhds hx] with v hv using F_DV hc h1 (hv _)
  have hd := ((hF.hasFDerivAt.comp x hD.hasFDerivAt).congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_id x)
  rw [mul_comm,ContinuousLinearMap.det,ContinuousLinearMap.det,← LinearMap.det_comp,
    ← ContinuousLinearMap.toLinearMap_comp,hd]
  simp

end CapillaryBS.Dual
