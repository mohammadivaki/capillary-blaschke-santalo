import CapillaryBS.DualSupport

/-! # The contact points of the two spheres and their common rim

The supporting point at y, multiplied by the support function, is G c y.
It attains equality in the definition of the Legendre transform.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

def belt (c : ℝ) (y : E (n+1)) := (1-c^2) • hor y

def G (c : ℝ) (y : E (n+1)) :=
  if z y ≤ c*‖y‖ then
    if -z y ≤ c*‖y‖ then belt c y else -F c (-y)
  else F c y

theorem G_upper (hy : c*‖y‖ < z y) : G c y = F c y :=
  ite_eq_right (not_le.mpr hy)

theorem G_lower (hc : 0 < c) (hy : c*‖y‖ < -z y) : G c y = -F c (-y) := by
  have ha : 0 ≤ c*‖y‖ := by positivity
  rw [G,ite_eq_left (show z y ≤ c*‖y‖ by linarith),ite_eq_right (not_le.mpr hy)]

theorem G_belt (hy : |z y| ≤ c*‖y‖) : G c y = belt c y := by
  rw [G,ite_eq_left ((le_abs_self _).trans hy),ite_eq_left ((neg_le_abs _).trans hy)]

theorem height_upper_ratio (hc : 0 < c) (h : c*‖y‖ < z y) :
    height c y = ratio c y * ‖y‖ := by
  rw [height_upper hc h,ratio,sub_mul,one_mul,
    div_mul_cancel₀ _ (norm_pos_z (sector_upper hc h)).ne']

theorem contact_upper (hc : 0 < c) (h1 : c < 1) (h : c*‖y‖ < z y) :
    admissible c (height c y) (F c y) ∧ ⟪F c y,y⟫ = height c y ^ 2 := by
  have hp := F_upper hc h1 h
  constructor
  · have hh := congrArg (fun r : ℝ => r^2) (translated_norm hc h1 hp)
    rw [norm_add_sq_real,real_inner_smul_right,inner_ax,norm_ax_sq,gauge_F hc h1 h,
      ← height_upper_ratio hc h] at hh
    rw [admissible,abs_of_pos hp]
    linarith only [hh]
  · rw [F,real_inner_smul_left,inner_sub_left,real_inner_smul_left,ax_inner,
      real_inner_self_eq_norm_sq]
    have he := height_upper_ratio hc h
    rw [height_upper hc h] at he ⊢
    calc
      _ = (ratio c y * ‖y‖) * (‖y‖ - c*z y) := by ring
      _ = _ := by rw [← he,sq]

theorem contact_belt (hc : 0 < c) (h1 : c < 1) (h : |z y| ≤ c*‖y‖) :
    admissible c (height c y) (belt c y) ∧ ⟪belt c y,y⟫ = height c y ^ 2 := by
  rw [height_belt h,mul_pow,Real.sq_sqrt (sin_sq_pos hc h1).le,belt]
  constructor
  · rw [admissible,z_smul,z_hor,mul_zero,abs_zero,mul_zero,add_zero,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,Real.sq_sqrt (sin_sq_pos hc h1).le]
    exact le_of_eq (by ring)
  · rw [real_inner_smul_left,hor_sq,hor,inner_sub_left,real_inner_smul_left,ax_inner,
      real_inner_self_eq_norm_sq,sq (z y)]

theorem contact (hc : 0 < c) (h1 : c < 1) (y : E (n+1)) :
    admissible c (height c y) (G c y) ∧ ⟪G c y,y⟫ = height c y ^ 2 := by
  by_cases hb : |z y| ≤ c*‖y‖
  · rw [G_belt hb]; exact contact_belt hc h1 hb
  push Not at hb
  rcases lt_abs.mp hb with hi|hi
  · rw [G_upper hi]; exact contact_upper hc h1 hi
  · have hl : c*‖-y‖ < z (-y) := by rw [z_neg,norm_neg]; linarith
    have hh := contact_upper hc h1 hl
    rw [height_neg,inner_neg_right] at hh
    rw [G_lower hc (by linarith),inner_neg_left]
    exact ⟨admissible_neg hh.1,hh.2⟩

theorem subgradient (hc : 0 < c) (h1 : c < 1) (x y : E (n+1)) :
    Vstar c x + ⟪G c x,y-x⟫ ≤ Vstar c y := by
  obtain ⟨ha,he⟩ := contact hc h1 x
  rw [height_sq hc h1,height_sq hc h1,inner_sub_right,he]
  linarith only [support_bound hc h1 (height_nonneg hc h1 x) ha y,
    sq_nonneg (height c y - height c x)]

theorem convex_Vstar (hc : 0 < c) (h1 : c < 1) :
    ConvexOn ℝ univ (Vstar (n := n) c) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let w := a • x + b • y
  have he : a * ⟪G c w,x-w⟫ + b * ⟪G c w,y-w⟫ = 0 := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,smul_sub,
      smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul,show a • x+b • y = w from rfl,
      sub_self,inner_zero_right]
  change Vstar c w ≤ a * Vstar c x + b * Vstar c y
  linarith only [he,congrArg (fun r => r * Vstar c w) hab,
    mul_le_mul_of_nonneg_left (subgradient hc h1 w x) ha,
    mul_le_mul_of_nonneg_left (subgradient hc h1 w y) hb]

end CapillaryBS.Dual
