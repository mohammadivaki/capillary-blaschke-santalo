import CapillaryBS.Basic

/-! # The cap and belt pieces of the Legendre transform on p. 6 -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

/-- Half the square of the support of the reflected cap. -/
def Vstar (c : ℝ) (y : E (n+1)) :=
  if c*‖y‖ < |z y| then (‖y‖ - c*|z y|)^2/2 else (1-c^2)*(‖y‖^2 - z y ^ 2)/2

def ratio (c : ℝ) (y : E (n+1)) := 1 - c * z y / ‖y‖

/-- The gradient of Vstar on the upper cone. -/
def F (c : ℝ) (y : E (n+1)) := ratio c y • (y - (c*‖y‖) • axial n)

theorem axis_z (n : ℕ) : z (axial n) = 1 := by
  simp [axial,z,EuclideanSpace.single]

theorem inner_ax (x : E (n+1)) : ⟪x, axial n⟫ = z x := by
  simp [axial,EuclideanSpace.inner_single_right,z]

theorem ax_inner (x : E (n+1)) : ⟪axial n,x⟫ = z x := by
  rw [real_inner_comm,inner_ax]

theorem axis_sq (n : ℕ) : ‖axial n‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq,inner_ax,axis_z]

theorem axis_norm (n : ℕ) : ‖axial n‖ = 1 := by
  nlinarith [axis_sq n,norm_nonneg (axial n)]

theorem norm_ax_sq (n : ℕ) (s : ℝ) : ‖s • axial n‖ ^ 2 = s^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,axis_sq,sq_abs,mul_one]

theorem z_abs (x : E (n+1)) : |z x| ≤ ‖x‖ := by
  rw [← inner_ax]
  simpa only [axis_norm, mul_one] using abs_real_inner_le_norm x (axial n)

theorem z_smul (t : ℝ) (x : E (n+1)) : z (t • x) = t * z x := rfl
theorem z_add (x y : E (n+1)) : z (x + y) = z x + z y := rfl
theorem z_sub (x y : E (n+1)) : z (x - y) = z x - z y := rfl
theorem z_neg (x : E (n+1)) : z (-x) = -z x := rfl
theorem z_zero (n : ℕ) : z (0 : E (n+1)) = 0 := rfl

theorem norm_pos_z (hx : 0 < z x) : 0 < ‖x‖ :=
  hx.trans_le ((le_abs_self _).trans (z_abs _))

theorem sin_sq_pos (hc : 0 < c) (h1 : c < 1) : 0 < 1 - c^2 := by nlinarith

theorem root_sq_pos (hc : 0 < c) (h1 : c < 1) (hx : 0 < ‖x‖) :
    0 < (1-c^2)*‖x‖^2 + c^2*(z x)^2 :=
  add_pos_of_pos_of_nonneg (mul_pos (sin_sq_pos hc h1) (sq_pos_of_pos hx)) (by positivity)

theorem root_pos (hc : 0 < c) (h1 : c < 1) (hx : 0 < ‖x‖) : 0 < root c x :=
  Real.sqrt_pos.mpr (root_sq_pos hc h1 hx)

theorem root_sq (hc : 0 < c) (h1 : c < 1) (x : E (n+1)) :
    root c x ^ 2 = (1-c^2)*‖x‖^2 + c^2*(z x)^2 := by
  have := sin_sq_pos hc h1
  exact Real.sq_sqrt (by positivity)

theorem gauge_pos (hc : 0 < c) (h1 : c < 1) (hx : 0 < ‖x‖) : 0 < gaugeC c x :=
  div_pos (add_pos_of_nonneg_of_pos (by positivity) (root_pos hc h1 hx)) (sin_sq_pos hc h1)

theorem ratio_pos (hc : 0 < c) (h1 : c < 1) (hy : 0 < ‖y‖) : 0 < ratio c y := by
  apply sub_pos.mpr
  rw [div_lt_iff₀ hy,one_mul]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (z_abs _)) hc.le).trans_lt
    (mul_lt_of_lt_one_left hy h1)

theorem z_F (c : ℝ) (y : E (n+1)) :
    z (F c y) = ratio c y * (z y - c*‖y‖) := by
  rw [F,z_smul,z_sub,z_smul,axis_z,mul_one]

theorem sector_upper (hc : 0 < c) (h : c*‖y‖ < z y) : 0 < z y :=
  lt_of_le_of_lt (by positivity) h

theorem F_upper (hc : 0 < c) (h1 : c < 1) (h : c*‖y‖ < z y) : 0 < z (F c y) := by
  rw [z_F]
  exact mul_pos (ratio_pos hc h1 (norm_pos_z (sector_upper hc h))) (sub_pos.mpr h)

end CapillaryBS.Dual
