import CapillaryBS.DualMongeAmpere

/-! # The Legendre transform of the squared gauge -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

theorem gauge_nonneg (hc : 0 < c) (h1 : c < 1) (x : E (n+1)) :
    0 ≤ gaugeC c x :=
  div_nonneg (add_nonneg (by positivity) (Real.sqrt_nonneg _)) (sin_sq_pos hc h1).le

theorem gauge_neg (c : ℝ) (x : E (n+1)) : gaugeC c (-x) = gaugeC c x := by
  simp [gaugeC,root,z_neg]

theorem gauge_quadratic (hc : 0 < c) (h1 : c < 1) (x : E (n+1)) :
    ‖x‖^2 + 2*c*gaugeC c x*|z x| = (1-c^2)*(gaugeC c x)^2 := by
  have he : (1-c^2)*gaugeC c x = c*|z x| + root c x := by
    rw [gaugeC,mul_div_cancel₀ _ (sin_sq_pos hc h1).ne']
  have hr : root c x = (1-c^2)*gaugeC c x - c*|z x| := by linarith only [he]
  have h := root_sq hc h1 x
  rw [hr] at h
  apply mul_left_cancel₀ (sin_sq_pos hc h1).ne'
  linear_combination -h + c^2 * sq_abs (z x)

theorem gauge_G (hc : 0 < c) (h1 : c < 1) (y : E (n+1)) :
    gaugeC c (G c y) = height c y := by
  by_cases hb : |z y| ≤ c*‖y‖
  · have hs := sin_sq_pos hc h1
    rw [G_belt hb,height_belt hb,belt,gaugeC,root,z_smul,z_hor,mul_zero,
      abs_zero,mul_zero,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos hs,zero_pow
      (by decide : 2 ≠ 0),mul_zero,add_zero,Real.sqrt_mul hs.le,
      Real.sqrt_sq (mul_nonneg hs.le (norm_nonneg _))]
    field_simp
  push Not at hb
  rcases lt_abs.mp hb with hi|hi
  · rw [G_upper hi,gauge_F hc h1 hi,height_upper_ratio hc hi]
  · have hl : c*‖-y‖ < z (-y) := by rw [z_neg,norm_neg]; linarith
    rw [G_lower hc (show c*‖y‖ < -z y by linarith),gauge_neg,gauge_F hc h1 hl,
      ← height_upper_ratio hc hl,height_neg]

theorem young_bound (hc : 0 < c) (h1 : c < 1) (x y : E (n+1)) :
    ⟪x,y⟫ - V c x ≤ Vstar c y := by
  have ha : admissible c (gaugeC c x) x := (gauge_quadratic hc h1 x).le
  rw [height_sq hc h1,V]
  linarith only [support_bound hc h1 (gauge_nonneg hc h1 x) ha y,
    sq_nonneg (height c y - gaugeC c x)]

theorem contact_equality (hc : 0 < c) (h1 : c < 1) (y : E (n+1)) :
    ⟪G c y,y⟫ - V c (G c y) = Vstar c y := by
  rw [(contact hc h1 y).2,V,gauge_G hc h1,height_sq hc h1]
  ring

theorem legendre_V (hc : 0 < c) (h1 : c < 1) (y : E (n+1)) :
    sSup (Set.range (fun x => ⟪x,y⟫ - V c x)) = Vstar c y := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨G c y,contact_equality hc h1 y⟩,by rintro _ ⟨x,rfl⟩; exact young_bound hc h1 x y⟩

end CapillaryBS.Dual
