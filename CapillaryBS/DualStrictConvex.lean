import CapillaryBS.DualGradient

/-! # Strict convexity of the squared gauge on the open orthant

Subtracting the tangent plane yields two nonnegative terms. Equality
forces equal gauges and then equal points on the translated sphere.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

def lifted (c : ℝ) (x : E (n+1)) := x + (c * gaugeC c x) • axial n

theorem norm_lifted (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) :
    ‖lifted c x‖ = gaugeC c x := translated_norm hc h1 (hx _)

theorem root_lifted (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) :
    root c x = gaugeC c x - c*z (lifted c x) := by
  rw [lifted,z_add,z_smul,axis_z]
  linarith only [gauge_relation hc h1 (show 0 < z x from hx _)]

theorem DV_scale (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) :
    root c x • DV c x = gaugeC c x • lifted c x := by
  rw [DV,smul_smul,mul_div_cancel₀ _ (root_pos hc h1 (norm_pos_z (show 0 < z x from hx _))).ne']
  rfl

theorem tangent_difference (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) (hy : y ∈ pos (n+1)) :
    2 * root c x * (V c y - V c x - ⟪DV c x,y-x⟫) =
    root c x * (gaugeC c y - gaugeC c x)^2 +
    gaugeC c x * (‖lifted c y - lifted c x‖^2 - (gaugeC c y - gaugeC c x)^2) := by
  have he : ⟪lifted c x,y-x⟫ =
      ⟪lifted c x,lifted c y⟫ - gaugeC c x^2 -
      c * (gaugeC c y - gaugeC c x) * z (lifted c x) := by
    have hh : y-x = lifted c y - lifted c x -
        (c*(gaugeC c y-gaugeC c x)) • axial n := by unfold lifted; module
    rw [hh,inner_sub_right,inner_sub_right,real_inner_smul_right,inner_ax,
      real_inner_self_eq_norm_sq,norm_lifted hc h1 hx]
  have hid : root c x * ⟪DV c x,y-x⟫ = gaugeC c x * ⟪lifted c x,y-x⟫ := by
    rw [← real_inner_smul_left,DV_scale hc h1 hx,real_inner_smul_left]
  rw [V,V,norm_sub_sq_real,norm_lifted hc h1 hx,norm_lifted hc h1 hy,
    real_inner_comm (lifted c x),mul_sub,mul_assoc 2 (root c x) ⟪DV c x,y-x⟫,
    hid,he,root_lifted hc h1 hx]
  ring

theorem strict_tangent (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1))
    (hy : y ∈ pos (n+1)) (hne : x ≠ y) : V c x + ⟪DV c x,y-x⟫ < V c y := by
  have hn := norm_pos_z (show 0 < z x from hx _)
  have hr := root_pos hc h1 hn
  have hg := gauge_pos hc h1 hn
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (lifted c y) (lifted c x)) 2
  rw [norm_lifted hc h1 hx,norm_lifted hc h1 hy,sq_abs] at hs
  rw [← sub_pos,← sub_sub]
  apply pos_of_mul_pos_right _ (mul_pos (by norm_num : (0:ℝ) < 2) hr).le
  rw [tangent_difference hc h1 hx hy]
  by_cases he : gaugeC c y = gaugeC c x
  · have hn' : lifted c y ≠ lifted c x := by
      unfold lifted
      rw [he]
      simpa using hne.symm
    rw [he,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,sub_zero]
    exact mul_pos hg (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn')))
  exact add_pos_of_pos_of_nonneg (mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr he)))
    (mul_nonneg hg.le (sub_nonneg.mpr hs))

theorem convex_pos (d : ℕ) : Convex ℝ (pos d) := by
  intro x hx y hy a b ha hb hab i
  change 0 < a * x i + b * y i
  rcases ha.eq_or_lt with he|ha
  · rw [← he,zero_mul,zero_add,show b = 1 by linarith,one_mul]
    exact hy i
  exact add_pos_of_pos_of_nonneg (mul_pos ha (hx _)) (mul_nonneg hb (hy _).le)

theorem strictConvexOn_V (hc : 0 < c) (h1 : c < 1) :
    StrictConvexOn ℝ (pos (n+1)) (V c) := by
  refine ⟨convex_pos _,?_⟩
  intro x hx y hy hne a b ha hb hab
  let w := a • x + b • y
  have hw : w ∈ pos (n+1) := convex_pos _ hx hy ha.le hb.le hab
  have hxw : w ≠ x := by
    intro he
    have h : b • (y-x) = 0 := by
      calc
        _ = w - (a+b) • x := by unfold w; module
        _ = 0 := by rw [he,hab,one_smul,sub_self]
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hb.ne')).symm
  have hyw : w ≠ y := by
    intro he
    have h : a • (x-y) = 0 := by
      calc
        _ = w - (a+b) • y := by unfold w; module
        _ = 0 := by rw [he,hab,one_smul,sub_self]
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left ha.ne'))
  have he : a * ⟪DV c w,x-w⟫ + b * ⟪DV c w,y-w⟫ = 0 := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,smul_sub,
      smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul,show a • x+b • y = w from rfl,
      sub_self,inner_zero_right]
  change V c w < a * V c x + b * V c y
  linarith only [he,congrArg (fun r => r * V c w) hab,
    mul_lt_mul_of_pos_left (strict_tangent hc h1 hw hx hxw) ha,
    mul_lt_mul_of_pos_left (strict_tangent hc h1 hw hy hyw) hb]

theorem injOn_DV_strict (hc : 0 < c) (h1 : c < 1) :
    InjOn (DV c) (pos (n+1)) := by
  intro x hx y hy he
  by_contra hne
  let w := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hw : w ∈ pos (n+1) :=
    convex_pos _ hx hy (by norm_num) (by norm_num) (by norm_num)
  have ht (a : E (n+1)) (ha : a ∈ pos (n+1)) :
      V c a + ⟪DV c a,w-a⟫ ≤ V c w := by
    by_cases h : a = w
    · simp [h]
    exact (strict_tangent hc h1 ha hw h).le
  have hs : V c w < (1/2:ℝ) • V c x + (1/2:ℝ) • V c y :=
    (strictConvexOn_V hc h1).2 hx hy hne (by norm_num) (by norm_num) (by norm_num)
  rw [smul_eq_mul,smul_eq_mul] at hs
  have ht' := ht x hx
  rw [he,show w-x = -(w-y) by unfold w; module,inner_neg_right] at ht'
  linarith only [ht',ht y hy,hs]

end CapillaryBS.Dual
