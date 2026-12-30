import CapillaryBS.ExampleOneBase

/-! # A regular defining function for a parallel body -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.ExampleOne
open CapillaryBS.Dual CapillaryBS.Oblique CapillaryLp.Steiner
variable {n : ℕ} {θ b c t l H r : ℝ} {x y u : E (n+1)}

variable (K : ConvexBody (E (n+1)))

def energy (x : E (n+1)) := ‖gap K x‖ ^ 2 / 2

theorem normal_ineq (x y : E (n+1)) :
    ⟪gap K x, gap K x - gap K y⟫ ≤ ⟪gap K x,x-y⟫ := by
  have hn := gap_normal (foot_mem K y) x
  have he : gap K x - gap K y = x - y + (foot K y - foot K x) := by
    unfold gap
    abel
  rw [he,inner_add_right]
  exact add_le_of_nonpos_right hn

theorem gap_lipschitz : LipschitzWith 1 (gap K) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  have h : ‖gap K x - gap K y‖ ^ 2 ≤ ⟪gap K x - gap K y, x-y⟫ := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_left]
    have h' := normal_ineq K y x
    rw [← neg_sub (gap K x), ← neg_sub x, inner_neg_right, inner_neg_right,neg_le_neg_iff] at h'
    exact sub_le_sub (normal_ineq K x y) h'
  have he := h.trans (real_inner_le_norm _ _)
  nlinarith [norm_nonneg (x-y)]

theorem remainder (x y : E (n+1)) :
    energy K y - energy K x - ⟪gap K x,y-x⟫ ∈ Icc 0 (‖y-x‖^2 / 2) := by
  constructor
  · have hh := normal_ineq K x y
    rw [inner_sub_right,real_inner_self_eq_norm_sq,← neg_sub y,inner_neg_right] at hh
    have he := sq_nonneg ‖gap K x - gap K y‖
    rw [norm_sub_sq_real] at he
    unfold energy
    linarith
  · have hm := pow_le_pow_left₀ (norm_nonneg _) (gap_le (foot_mem K x) y) 2
    rw [show y - foot K x = gap K x + (y-x) by unfold gap; abel,norm_add_sq_real] at hm
    unfold energy
    linarith

theorem energy_gradient (x : E (n+1)) : HasGradientAt (energy K) (gap K x) x := by
  change HasFDerivAt (energy K) (InnerProductSpace.toDual ℝ _ (gap K x)) x
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have he := remainder K x y
  rw [InnerProductSpace.toDual_apply_apply,Real.norm_eq_abs,abs_of_nonneg he.1]
  rw [mem_ball,dist_eq_norm] at hy
  exact he.2.trans (by nlinarith [norm_nonneg (y-x)])

theorem energy_C11 : ContDiff ℝ 1 (energy K) ∧ LipschitzWith 1 (gradient (energy K)) := by
  have hg : gradient (energy K) = gap K := funext fun x => (energy_gradient K x).gradient
  rw [hg,contDiff_one_iff_fderiv]
  refine ⟨⟨fun x => (energy_gradient K x).differentiableAt,?_⟩,gap_lipschitz K⟩
  have he : fderiv ℝ (energy K) = (InnerProductSpace.toDual ℝ _) ∘ (gap K) :=
    funext fun x => (energy_gradient K x).hasFDerivAt.fderiv
  rw [he]
  exact (InnerProductSpace.toDual ℝ _).continuous.comp (gap_cont K)

end CapillaryBS.ExampleOne
