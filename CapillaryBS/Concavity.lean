import CapillaryBS.Basic

/-! # The Hessian calculation in Lemma 2.1

We use t and r = t + (1-c²)s as linear coordinates. The second derivative
along a line is the quadratic form on p. 5.
-/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

namespace Hessian

def line (a b x : ℝ) := a + x*b
def arc (a b r s x : ℝ) := √(line a b x * line r s x)

variable {a b r s x : ℝ}

theorem line_deriv (a b x : ℝ) : HasDerivAt (line a b) b x := by
  have hd := ((hasDerivAt_id' x).mul_const b).const_add a
  rw [one_mul] at hd
  exact hd

theorem first (h : 0 < line a b x * line r s x) :
    HasDerivAt (arc a b r s)
      ((b * line r s x + line a b x * s) / (2 * arc a b r s x)) x :=
  ((line_deriv a b x).fun_mul (line_deriv r s x)).sqrt h.ne'

theorem second (h : 0 < line a b x * line r s x) :
    HasDerivAt (deriv (arc a b r s))
      (- (b * line r s x - line a b x * s)^2 / (4 * arc a b r s x ^ 3)) x := by
  have ha : 0 < arc a b r s x := sqrt_pos.mpr h
  have he : arc a b r s x ^ 2 = line a b x * line r s x := sq_sqrt h.le
  have hv := ((line_deriv r s x).const_mul b).fun_add ((line_deriv a b x).mul_const s)
  have hd := hv.div ((first h).const_mul 2) (by positivity)
  have hh : deriv (arc a b r s) =ᶠ[𝓝 x] fun y =>
      (b * line r s y + line a b y * s) / (2 * arc a b r s y) := by
    filter_upwards [((line_deriv a b x).continuousAt.mul (line_deriv r s x).continuousAt).eventually
      (lt_mem_nhds h)] with y hy
    exact (first hy).deriv
  apply (hd.congr_of_eventuallyEq hh).congr_deriv
  field_simp
  nlinarith only [congrArg (fun z => 4*b*s*z) he]

theorem segment (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s) :
    ConcaveOn ℝ (Icc 0 1) (arc a (b-a) r (s-r)) := by
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      0 < line a (b-a) x * line r (s-r) x := by
    have H {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < line u (v-u) x := by
      unfold line
      rcases hx.1.eq_or_lt with h|h
      · rw [← h,zero_mul,add_zero]; exact hu
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) hu.le, mul_pos h hv]
    exact mul_pos (H ha hb) (H hr hs)
  apply concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
    (fun x hx => (first (hp x hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (second (hp x hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [Function.iterate_succ_apply', Function.iterate_one,(second (hp x hx)).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (mul_nonneg (by norm_num) (pow_nonneg (sqrt_nonneg _) _))

theorem tangent (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s) :
    √(b*s) ≤ √(a*r) + ((b-a)*r + a*(s-r))/(2*√(a*r)) := by
  have h := (segment ha hb hr hs).slope_le_of_hasDerivAt
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
    (first (by simpa [line] using mul_pos ha hr))
  simp [slope_def_field, arc,line] at h
  linarith

end Hessian
end CapillaryBS
