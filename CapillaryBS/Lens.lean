import CapillaryBS.Mass
import CapillaryBS.Polar

/-! # The convex body C and its gauge, equation (2.1) -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryBS.Dual

private theorem inside_ball {v : E d} (h : ‖v‖ < 1) :
    (0:E d) ∈ interior ((ConvexBody.closedBall v 1 zero_le_one) : Set (E d)) := by
  rw [ConvexBody.coe_closedBall,interior_closedBall _ one_ne_zero,mem_ball,dist_zero_left]
  exact h

theorem axis_lt (n : ℕ) (hc : 0 < c) (h1 : c < 1) : ‖c • axial n‖ < 1 := by
  rwa [norm_smul,axis_norm,mul_one,Real.norm_of_nonneg hc.le]

def lens (n : ℕ) (hc : 0 < c) (h1 : c < 1) : ConvexBody (E (n+1)) :=
  ConvexBody.interOfZeroMemInterior _ _
    (inside_ball (v:=-(c • axial n)) (by rw [norm_neg]; exact axis_lt n hc h1))
    (inside_ball (axis_lt n hc h1))

theorem lens_center (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    (0:E (n+1)) ∈ interior (lens n hc h1 : Set _) := by
  rw [lens,ConvexBody.coe_interOfZeroMemInterior]
  apply ConvexBody.zero_mem_interior_inter
  · exact inside_ball (by rw [norm_neg]; exact axis_lt n hc h1)
  · exact inside_ball (axis_lt n hc h1)

theorem lens_mem (hc : 0 < c) (h1 : c < 1) (x : E (n+1)) :
    x ∈ lens n hc h1 ↔ admissible c 1 x := by
  change x ∈ (lens n hc h1 : Set (E (n+1))) ↔ _
  rw [lens,ConvexBody.coe_interOfZeroMemInterior,ConvexBody.coe_closedBall,
    ConvexBody.coe_closedBall,mem_inter_iff,mem_closedBall,mem_closedBall,dist_eq_norm,
    dist_eq_norm,sub_neg_eq_add,← sq_le_sq₀ (norm_nonneg _) zero_le_one,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one,norm_add_sq_real,norm_sub_sq_real,
    real_inner_smul_right,inner_ax,norm_ax_sq,admissible]
  rcases le_total 0 (z x) with h|h
  · rw [abs_of_nonneg h]
    constructor
    · intro he; linarith [he.1]
    · intro he
      constructor <;> nlinarith
  · rw [abs_of_nonpos h]
    constructor
    · intro he; linarith [he.2]
    · intro he
      constructor <;> nlinarith

theorem lens_unconditional (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    Unconditional (lens n hc h1) := by
  apply Invariant.support
  intro x hx y h
  change x ∈ lens n hc h1 at hx
  change y ∈ lens n hc h1
  rw [lens_mem,admissible,norm_abs_eq h,z,h] at hx
  exact (lens_mem hc h1 y).mpr hx

theorem lens_upper (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    {x | x ∈ lens n hc h1 ∧ 0 ≤ z x} = unitCap c := by
  ext x
  simp only [unitCap,mem_ofPred_eq,lens_mem,admissible]
  rw [and_comm,← sq_le_sq₀ (norm_nonneg _) zero_le_one,norm_add_sq_real,
    real_inner_smul_right,inner_ax,norm_ax_sq]
  exact and_congr_right fun h => by rw [abs_of_nonneg h]; constructor <;> intro H <;> linarith

theorem gauge_le (hc : 0 < c) (h1 : c < 1) (x : E (n+1)) {t : ℝ} (ht : 0 < t) :
    gaugeC c x ≤ t ↔ admissible c t x := by
  have hd := sin_sq_pos hc h1
  have hr := root_sq hc h1 x
  have he : ((1-c^2)*t-c*|z x|)^2 - root c x ^ 2 =
      (1-c^2)*((1-c^2)*t^2 - (‖x‖^2+2*c*t*|z x|)) := by
    rw [hr]
    linear_combination c^2 * sq_abs (z x)
  rw [gaugeC,div_le_iff₀ hd,mul_comm t,add_comm,← le_sub_iff_add_le,admissible]
  constructor
  · intro h
    apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_right _ hd
    rw [← he]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  · intro h
    have hm : 0 ≤ (1-c^2)*t-c*|z x| := by
      apply nonneg_of_mul_nonneg_right _ ht
      nlinarith only [h,sq_nonneg ‖x‖,show 0 ≤ c*t*|z x| by positivity]
    apply le_of_sq_le_sq _ hm
    rw [← sub_nonneg,he]
    exact mul_nonneg hd.le (sub_nonneg.mpr h)

end CapillaryBS
