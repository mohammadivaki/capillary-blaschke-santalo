import CapillaryBS.DualStrictConvex

/-! # The positive definite Hessian in Lemma 2.3

For the translated point U = x + c g e one has ‖U‖ = g, where g is
the gauge. Differentiating r DV = g U, we write the Hessian as the sum of
the radial term and the squared length of the tangential component.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

def dg (c : ℝ) (x : E (n+1)) := fderiv ℝ (gaugeC c) x

theorem dg_at (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) :
    HasFDerivAt (gaugeC c) (dg c x) x :=
  ((gauge_smooth hc h1 (show 0 < z x from hx _)).1.differentiableAt (by simp)).hasFDerivAt

theorem inner_DV (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) (v : E (n+1)) :
    ⟪DV c x,v⟫ = gaugeC c x * dg c x v := by
  have hd : HasFDerivAt (V c) _ x := ((dg_at hc h1 hx).pow 2).mul_const (2:ℝ)⁻¹
  have h := DFunLike.congr_fun ((DV_grad hc h1 hx).hasFDerivAt.unique hd) v
  simp [InnerProductSpace.toDual_apply_apply,two_smul] at h
  linarith only [h]

theorem inner_lifted (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) (v : E (n+1)) :
    ⟪lifted c x,v⟫ = root c x * dg c x v := by
  apply mul_left_cancel₀ (gauge_pos hc h1 (norm_pos_z (show 0 < z x from hx _))).ne'
  rw [← real_inner_smul_left,← DV_scale hc h1 hx,real_inner_smul_left,inner_DV hc h1 hx,
    mul_left_comm]

theorem lifted_derivative (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) (v : E (n+1)) :
    root c x • fderiv ℝ (DV c) x v +
      ((1-c^2) * dg c x v - c*z v) • DV c x =
      gaugeC c x • (v + (c * dg c x v) • axial n) + dg c x v • lifted c x := by
  have hg := dg_at hc h1 hx
  have hd := ((smooth_DV hc h1 (show 0 < z x from hx _)).differentiableAt
    (by simp)).hasFDerivAt
  have hl := (((hg.const_mul (1-c^2)).fun_sub ((z_diff x).const_mul c))).fun_smul hd
  have hr := hg.fun_smul ((hasFDerivAt_id x).fun_add ((hg.const_mul c).smul_const (axial n)))
  have he : (fun y : E (n+1) => ((1-c^2)*gaugeC c y - c*z y) • DV c y) =ᶠ[𝓝 x]
      (fun y => gaugeC c y • lifted c y) := by
    filter_upwards [(open_pos _).mem_nhds hx] with y hy
    rw [gauge_relation hc h1 (show 0 < z y from hy _),add_sub_cancel_left,DV_scale hc h1 hy]
  have h := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq he)) v
  simp only [id_eq] at h
  rw [gauge_relation hc h1 (show 0 < z x from hx _),add_sub_cancel_left] at h
  exact h

theorem hessian_pairing (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) (v w : E (n+1)) :
    root c x * ⟪fderiv ℝ (DV c) x v,w⟫ = root c x * dg c x v * dg c x w +
    gaugeC c x * (⟪v,w⟫ + c * (dg c x v * z w + dg c x w * z v) -
      (1-c^2)*dg c x v*dg c x w) := by
  have he := congrArg (fun u => ⟪u,w⟫) (lifted_derivative hc h1 hx v)
  simp only [inner_add_left,real_inner_smul_left,ax_inner,inner_DV hc h1 hx,
    inner_lifted hc h1 hx] at he
  linarith only [he]

theorem hessian_symmetric (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) (v w : E (n+1)) :
    ⟪fderiv ℝ (DV c) x v,w⟫ = ⟪v,fderiv ℝ (DV c) x w⟫ := by
  apply mul_left_cancel₀ (root_pos hc h1 (norm_pos_z (show 0 < z x from hx _))).ne'
  rw [real_inner_comm (fderiv ℝ (DV c) x w),hessian_pairing hc h1 hx,
    hessian_pairing hc h1 hx,real_inner_comm v w]
  ring

theorem hessian_quadratic (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) (v : E (n+1)) :
    root c x * ⟪fderiv ℝ (DV c) x v,v⟫ = root c x * (dg c x v)^2 +
    gaugeC c x * (‖v + (c * dg c x v) • axial n‖^2 - (dg c x v)^2) := by
  rw [hessian_pairing hc h1 hx,real_inner_self_eq_norm_sq,norm_add_sq_real,
    real_inner_smul_right,inner_ax,norm_ax_sq]
  ring

theorem hessian_pos (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) {v : E (n+1)}
    (hv : v ≠ 0) : 0 < ⟪fderiv ℝ (DV c) x v,v⟫ := by
  have hn := norm_pos_z (show 0 < z x from hx _)
  have hr := root_pos hc h1 hn
  have hg := gauge_pos hc h1 hn
  have he : ⟪lifted c x, v + (c * dg c x v) • axial n⟫ = gaugeC c x * dg c x v := by
    rw [inner_add_right,real_inner_smul_right,inner_ax,inner_lifted hc h1 hx,root_lifted hc h1 hx]
    ring
  have hh := abs_real_inner_le_norm (lifted c x) (v + (c * dg c x v) • axial n)
  rw [he,abs_mul,abs_of_pos hg,norm_lifted hc h1 hx,mul_le_mul_iff_right₀ hg] at hh
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  apply pos_of_mul_pos_right _ hr.le
  rw [hessian_quadratic hc h1 hx]
  by_cases hd : dg c x v = 0
  · rw [hd,mul_zero,zero_smul,add_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,zero_add,sub_zero]
    exact mul_pos hg (sq_pos_of_pos (norm_pos_iff.mpr hv))
  exact add_pos_of_pos_of_nonneg (mul_pos hr (sq_pos_of_ne_zero hd))
    (mul_nonneg hg.le (sub_nonneg.mpr hs))

end CapillaryBS.Dual
