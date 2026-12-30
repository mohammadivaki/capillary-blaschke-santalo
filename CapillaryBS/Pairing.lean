import CapillaryBS.Concavity
import CapillaryBS.DualBase

/-! # Concavity in the squared coordinates and (2.2) -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryBS.Dual

def sqrtVec (x : E d) : E d := WithLp.toLp 2 (fun i => √(x i))
def gm (x y : E d) : E d := WithLp.toLp 2 (fun i => √(x i*y i))

theorem gm_pos {x y : E d} (hx : x ∈ pos d) (hy : y ∈ pos d) :
    gm x y ∈ pos d := fun i => sqrt_pos.mpr (mul_pos (hx i) (hy i))

theorem convex_pos (d : ℕ) : Convex ℝ (pos d) := by
  intro x hx y hy a b ha hb h i
  change 0 < a*x i + b*y i
  rcases ha.eq_or_lt with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hx i).le) (mul_pos (by linarith) (hy i))
  exact add_pos_of_pos_of_nonneg (mul_pos h' (hx i)) (mul_nonneg hb (hy i).le)

theorem pos_ne_zero {x : E (n+1)} (hx : x ∈ pos (n+1)) : x ≠ 0 :=
  (norm_pos_iff.mp (norm_pos_z (x := x) (hx _)))

theorem norm_sq (x : E d) : ‖x‖^2 = ∑ i, x i ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]

theorem dot (x y : E d) : ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

theorem z_continuous : Continuous (z : E (n+1) → ℝ) :=
  (EuclideanSpace.proj (Fin.last n)).continuous

namespace Hessian

def Q (c : ℝ) (x : E (n+1)) := (1-c^2)*(∑ i, x i) + c^2*z x

def value (c a r : ℝ) := (c^2*a + r + 2*c*√(a*r))/(1-c^2)^2

theorem expanded (hc : 0 < c) (h1 : c < 1) {x : E (n+1)} (hx : x ∈ pos (n+1)) :
    2 * V c x = value c (z x ^ 2) (root c x ^ 2) := by
  have hz : 0 < z x := hx _
  have hr := root_pos hc h1 (norm_pos_z hz)
  rw [V, gaugeC, abs_of_pos hz, value, sqrt_mul (sq_nonneg _), sqrt_sq hz.le,sqrt_sq hr.le,div_pow]
  ring

theorem coord (hc : 0 < c) (h1 : c < 1) {x : E (n+1)} (hx : x ∈ pos (n+1)) :
    2 * V c (sqrtVec x) = value c (z x) (Q c x) := by
  have he (i) : sqrtVec x i ^ 2 = x i := sq_sqrt (hx i).le
  have h : sqrtVec x ∈ pos (n+1) := fun i => sqrt_pos.mpr (hx i)
  rw [expanded hc h1 h,root_sq hc h1,norm_sq,Q]
  simp only [z,he]

theorem qpos (hc : 0 < c) (h1 : c < 1) {x : E (n+1)} (hx : x ∈ pos (n+1)) :
    0 < Q c x :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sin_sq_pos hc h1).le
    (Finset.sum_nonneg fun i _ => (hx i).le)) (mul_pos (by positivity) (hx _))

theorem blend {a b s t r u : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) :
    a * value c s r + b * value c t u ≤ value c (a*s+b*t) (a*r+b*u) := by
  have H := (segment hs ht hr hu).2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) ha hb hab
  simp only [smul_eq_mul,arc,line,mul_zero,mul_one,zero_mul,zero_add,add_zero,
    one_mul,add_sub_cancel] at H
  rw [show s+b*(t-s) = a*s+b*t by linear_combination -s * hab,
      show r+b*(u-r) = a*r+b*u by linear_combination -r * hab] at H
  unfold value
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left H hc.le]

end Hessian
open Hessian

theorem lemma_2_1 (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    ConcaveOn ℝ (pos (n+1)) (fun x => V c (sqrtVec x)) := by
  refine ⟨convex_pos _,?_⟩
  intro x hx y hy a b ha hb hab
  have h := blend hc ha hb hab (show 0 < z x from hx _) (show 0 < z y from hy _)
    (qpos hc h1 hx) (qpos hc h1 hy)
  have he : Q c (a • x + b • y) = a * Q c x + b * Q c y := by
    simp only [Q,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,z_add,z_smul]
    ring
  rw [← he,← z_smul a x,← z_smul b y,← z_add,
    ← coord hc h1 hx,← coord hc h1 hy,← coord hc h1 (convex_pos _ hx hy ha hb hab)] at h
  simp only [smul_eq_mul]
  linarith only [h]

end CapillaryBS
