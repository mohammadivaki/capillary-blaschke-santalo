import CapillaryBS.DualBase

/-! # The determinant in Lemma 2.2

On the upper cone the support is h(y) = ‖y‖ - c yₙ. The gradient of h²/2
is h(y)/‖y‖ times (y - c ‖y‖ eₙ). Its derivative is a composition
of two rank-one perturbations of the identity and a dilation. This computes
the support-function determinant for the translated unit sphere directly.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

def coord (n : ℕ) : E (n+1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last n)

theorem coord_apply (x : E (n+1)) : coord n x = z x := rfl
theorem z_diff (x : E (n+1)) : HasFDerivAt z (coord n) x := (coord n).hasFDerivAt
theorem z_smooth (n : ℕ) : ContDiff ℝ ∞ (@z n) := (coord n).contDiff
theorem z_cont (n : ℕ) : Continuous (@z n) := (coord n).continuous

def drad (y : E (n+1)) := ‖y‖⁻¹ • innerSL ℝ y

theorem drad_apply (y v : E (n+1)) : drad y v = ‖y‖⁻¹ * ⟪y,v⟫ := rfl

theorem drad_y (hy : 0 < ‖y‖) : drad y y = ‖y‖ := by
  rw [drad_apply, real_inner_self_eq_norm_sq]
  field_simp

theorem drad_axis (y : E (n+1)) : drad y (axial n) = z y / ‖y‖ := by
  rw [drad_apply,inner_ax,div_eq_inv_mul]

theorem norm_diff (hy : 0 < ‖y‖) : HasFDerivAt (fun v => ‖v‖) (drad y) y := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq).sqrt (sq_pos_of_pos hy).ne'
  simp only [id_eq,sqrt_sq (norm_nonneg _)] at h
  apply h.congr_fderiv
  ext v
  simp [drad,two_smul]
  ring

def shift (c : ℝ) (y : E (n+1)) := y - (c*‖y‖) • axial n

def dshift (c : ℝ) (y : E (n+1)) :=
  ContinuousLinearMap.id ℝ (E (n+1)) - (c • drad y).smulRight (axial n)

theorem shift_diff (c : ℝ) (hy : 0 < ‖y‖) :
    HasFDerivAt (shift c) (dshift c y) y :=
  (hasFDerivAt_id y).fun_sub (((norm_diff hy).const_mul c).smul_const _)

theorem dshift_y (c : ℝ) (hy : 0 < ‖y‖) : dshift c y y = shift c y := by
  simp [dshift,shift,drad_y hy]

theorem det_dshift (c : ℝ) (y : E (n+1)) : (dshift c y).det = ratio c y := by
  have h : (dshift c y).toLinearMap =
      LinearMap.transvection ((-c) • (drad y).toLinearMap) (axial n) := by
    ext1 v
    simp [dshift, LinearMap.transvection.apply, sub_eq_add_neg]
  rw [ContinuousLinearMap.det,h,LinearMap.transvection.det]
  simp [ratio,drad_axis]
  ring

theorem smooth_ratio (c : ℝ) (hy : 0 < ‖y‖) : ContDiffAt ℝ ∞ (ratio c) y :=
  contDiffAt_const.sub ((contDiffAt_const.mul (z_smooth n).contDiffAt).fun_div
    (contDiffAt_id.norm ℝ (norm_pos_iff.mp hy)) hy.ne')

theorem smooth_F (c : ℝ) (hy : 0 < ‖y‖) : ContDiffAt ℝ ∞ (F c) y :=
  (smooth_ratio c hy).smul (contDiffAt_id.sub
    ((contDiffAt_const.mul (contDiffAt_id.norm ℝ (norm_pos_iff.mp hy))).smul contDiffAt_const))

theorem ratio_diff_y (c : ℝ) (hy : 0 < ‖y‖) : fderiv ℝ (ratio c) y y = 0 := by
  have hd := ((smooth_ratio c hy).differentiableAt (by simp)).hasFDerivAt
  have hp := hd.fun_mul (norm_diff hy)
  have he : (fun v => ratio c v * ‖v‖) =ᶠ[𝓝 y] fun v => ‖v‖ - c * z v := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)] with v hv
    rw [ratio,sub_mul,one_mul,div_mul_cancel₀ _ (ne_of_gt hv)]
  have heq := hp.unique (((norm_diff hy).fun_sub ((z_diff _).const_mul c)).congr_of_eventuallyEq he)
  have h := DFunLike.congr_fun heq y
  change ratio c y * drad y y + ‖y‖ * fderiv ℝ (ratio c) y y = drad y y - c * z y at h
  rw [drad_y hy,ratio,sub_mul,one_mul,div_mul_cancel₀ _ hy.ne'] at h
  exact (mul_eq_zero.mp (add_eq_left.mp h)).resolve_left hy.ne'

private theorem det_dilate (u : E (n+1)) (l : E (n+1) →L[ℝ] ℝ)
    {t : ℝ} (ht : 0 < t) (hl : l u = 0) :
    (t • ContinuousLinearMap.id ℝ (E (n+1)) + l.smulRight u).det = t^(n+1) := by
  have he : (t • ContinuousLinearMap.id ℝ (E (n+1)) + l.smulRight u).toLinearMap =
      t • LinearMap.transvection (t⁻¹ • l.toLinearMap) u := by
    ext1 v
    simp [LinearMap.transvection.apply,smul_add,smul_smul,ht.ne']
  rw [ContinuousLinearMap.det,he,LinearMap.det_smul,LinearMap.transvection.det]
  simp [E,hl]

theorem det_F (hc : 0 < c) (h1 : c < 1) (hy : 0 < ‖y‖) :
    (fderiv ℝ (F c) y).det = jac c y := by
  let L := fderiv ℝ (ratio c) y
  have hd := ((smooth_ratio c hy).differentiableAt (by simp)).hasFDerivAt
  have he : HasFDerivAt (F c) ((dshift c y).comp
      (ratio c y • ContinuousLinearMap.id ℝ (E (n+1)) + L.smulRight y)) y := by
    apply (hd.fun_smul (shift_diff c hy)).congr_fderiv
    ext1 v
    simp [L,map_smul,dshift_y c hy]
  rw [he.fderiv, ContinuousLinearMap.det,ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]
  change (dshift c y).det * (ratio c y • ContinuousLinearMap.id ℝ (E (n+1)) + L.smulRight y).det = _
  rw [det_dshift,det_dilate y L (ratio_pos hc h1 hy) (ratio_diff_y c hy)]
  change ratio c y * ratio c y ^ (n + 1) = ratio c y ^ ((n+1)+1)
  rw [pow_succ _ (n+1),mul_comm]

end CapillaryBS.Dual
