import CapillaryBS.DualGradient

/-! # The two pieces of the supporting hyperplane inequality

We keep the scale t explicit. At t = 1 the constraint on v is the
equation of the reflected body on p. 5. On the belt the supporting point
lies on the common rim of the two spheres.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

def height (c : ℝ) (y : E (n+1)) :=
  if c * ‖y‖ < |z y| then ‖y‖ - c*|z y| else Real.sqrt (1-c^2) * ‖hor y‖

def admissible (c t : ℝ) (v : E (n+1)) : Prop :=
  ‖v‖^2 + 2*c*t*|z v| ≤ (1-c^2)*t^2

theorem hor_inner (x y : E (n+1)) : ⟪hor x,hor y⟫ = ⟪x,y⟫ - z x * z y := by
  change ⟪hor x, y - z y • axial n⟫ = _
  rw [inner_sub_right,real_inner_smul_right,inner_ax,z_hor,mul_zero,sub_zero,
    hor,inner_sub_left,real_inner_smul_left,ax_inner]

theorem height_sq (hc : 0 < c) (h1 : c < 1) (y : E (n+1)) :
    Vstar c y = height c y ^ 2 / 2 := by
  unfold Vstar height
  split
  · rfl
  · rw [mul_pow,Real.sq_sqrt (sin_sq_pos hc h1).le,hor_sq]

theorem height_neg (c : ℝ) (y : E (n+1)) : height c (-y) = height c y := by
  have he : hor (-y) = -hor y := by rw [hor,z_neg,neg_smul,hor]; module
  simp only [height,he,z_neg,abs_neg,norm_neg]

theorem height_upper (hc : 0 < c) (h : c*‖y‖ < z y) :
    height c y = ‖y‖ - c*z y := by
  rw [height,abs_of_pos (sector_upper hc h),ite_eq_left h]

theorem height_belt (h : |z y| ≤ c*‖y‖) :
    height c y = Real.sqrt (1-c^2)*‖hor y‖ :=
  ite_eq_right (not_lt.mpr h)

theorem height_nonneg (hc : 0 < c) (h1 : c < 1) (y : E (n+1)) : 0 ≤ height c y := by
  unfold height
  split
  · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (z_abs y) hc.le).trans
      (mul_le_of_le_one_left (norm_nonneg y) h1.le))
  · positivity

variable {v : E (n+1)} {t : ℝ}

theorem admissible_neg (hv : admissible c t v) : admissible c t (-v) := by
  simpa only [admissible,z_neg,norm_neg,abs_neg] using hv

theorem admissible_upper (hc : 0 < c) (ht : 0 ≤ t) (hv : admissible c t v) :
    ‖v + (c*t) • axial n‖ ≤ t := by
  apply le_of_sq_le_sq _ ht
  rw [norm_add_sq_real,real_inner_smul_right,inner_ax,norm_ax_sq]
  unfold admissible at hv
  linarith only [hv,mul_le_mul_of_nonneg_left (le_abs_self (z v)) (show 0 ≤ c*t by positivity)]

theorem upper_bound (hc : 0 < c) (ht : 0 ≤ t) (hv : admissible c t v)
    (hy : c*‖y‖ < z y) : ⟪v,y⟫ ≤ t * height c y := by
  have h := (real_inner_le_norm (v + (c*t) • axial n) y).trans
    (mul_le_mul_of_nonneg_right (admissible_upper hc ht hv) (norm_nonneg y))
  rw [inner_add_left,real_inner_smul_left,ax_inner] at h
  rw [height_upper hc hy]
  linarith only [h]

private theorem hor_bound (hc : 0 < c) (h1 : c < 1) (ht : 0 ≤ t)
    (hv : admissible c t v) :
    Real.sqrt (1-c^2)*‖hor v‖ + c*|z v| ≤ (1-c^2)*t := by
  let s := Real.sqrt (1-c^2)
  have hs : s^2 = 1-c^2 := Real.sq_sqrt (sin_sq_pos hc h1).le
  have hh : ‖hor v‖^2 + (|z v| + c*t)^2 ≤ t^2 := by
    rw [hor_sq,add_sq,sq_abs]
    unfold admissible at hv
    linarith only [hv]
  have hp : (s*‖hor v‖ + c*(|z v|+c*t))^2 ≤ t^2 := by
    calc
      _ ≤ (s^2+c^2)*(‖hor v‖^2 + (|z v|+c*t)^2) := by
        linear_combination sq_nonneg (s*(|z v|+c*t)-c*‖hor v‖)
      _ ≤ t^2 := by rw [hs,sub_add_cancel,one_mul]; exact hh
  change s*‖hor v‖ + c*|z v| ≤ (1-c^2)*t
  linarith only [le_of_sq_le_sq hp ht]

private theorem belt_slope (hc : 0 < c) (h1 : c < 1) (hy : |z y| ≤ c*‖y‖) :
    Real.sqrt (1-c^2)*|z y| ≤ c*‖hor y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (sin_sq_pos hc h1).le,sq_abs,hor_sq]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs,mul_pow] at hh
  linarith only [hh]

theorem belt_bound (hc : 0 < c) (h1 : c < 1) (ht : 0 ≤ t) (hv : admissible c t v)
    (hy : |z y| ≤ c*‖y‖) : ⟪v,y⟫ ≤ t * height c y := by
  have hp := Real.sqrt_pos.mpr (sin_sq_pos hc h1)
  have h := real_inner_le_norm (hor v) (hor y)
  rw [hor_inner] at h
  have hz : z v * z y ≤ |z v| * |z y| := by rw [← abs_mul]; exact le_abs_self _
  apply le_of_mul_le_mul_left _ hp
  rw [height_belt hy]
  calc
    _ ≤ Real.sqrt (1-c^2)*(‖hor v‖*‖hor y‖ + |z v| * |z y|) :=
      mul_le_mul_of_nonneg_left (by linarith only [h,hz]) hp.le
    _ ≤ (1-c^2)*t*‖hor y‖ := by
      linarith only [mul_le_mul_of_nonneg_right (hor_bound hc h1 ht hv) (norm_nonneg (hor y)),
        mul_le_mul_of_nonneg_left (belt_slope hc h1 hy) (abs_nonneg (z v))]
    _ = _ := by
      linear_combination -t * ‖hor y‖ * Real.sq_sqrt (sin_sq_pos hc h1).le

theorem support_bound (hc : 0 < c) (h1 : c < 1) (ht : 0 ≤ t) (hv : admissible c t v)
    (y : E (n+1)) : ⟪v,y⟫ ≤ t * height c y := by
  by_cases hb : |z y| ≤ c*‖y‖
  · exact belt_bound hc h1 ht hv hb
  push Not at hb
  rcases lt_abs.mp hb with hi|hi
  · exact upper_bound hc ht hv hi
  · have hl : c*‖-y‖ < z (-y) := by rw [z_neg,norm_neg]; linarith
    simpa only [inner_neg_neg,height_neg] using upper_bound hc ht (admissible_neg hv) hl

end CapillaryBS.Dual
