import CapillaryBS.ObliqueContact

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.Oblique
open CapillaryBS.Dual
set_option maxHeartbeats 1500000

variable {n : ℕ} {θ b c t ψ : ℝ}
/-- The squared norm used in the proof of (3.1). -/
def g (b t : ℝ) := (b⁻¹)^2 * cos t^2 + b^2 * sin t^2

theorem g_eq (b t : ℝ) : g b t = ‖stretch b (circle t)‖^2 := by
  rw [stretch_sq]
  rfl

theorem g_deriv (b t : ℝ) :
    HasDerivAt (g b) ((b^2 - (b⁻¹)^2) * sin (2*t)) t := by
  convert (((hasDerivAt_cos t).pow 2).const_mul ((b⁻¹)^2)).add
    (((hasDerivAt_sin t).pow 2).const_mul (b^2)) using 1
  · rfl
  rw [sin_two_mul]
  ring

theorem g_decreasing (hb : 1 < b) : StrictAntiOn (g b) (Ioo (-(π/2)) 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (by unfold g; fun_prop)
  intro x hx
  rw [interior_Ioo] at hx
  rw [(g_deriv b x).deriv]
  have hi := inv_lt_one_of_one_lt₀ hb
  have hp : 0 < b := by linarith
  exact mul_neg_of_pos_of_neg (by nlinarith [inv_pos.mpr hp])
    (sin_neg_of_neg_of_neg_pi_lt (by linarith [hx.2]) (by linarith [hx.1]))

def width (b : ℝ) := (b^3)⁻¹
def phi (θ : ℝ) := π/2 - θ

theorem phi_range (hθ : θ ∈ Ioo (π/2) π) : phi θ ∈ Ioo (-(π/2)) 0 := by
  unfold phi
  constructor <;> linarith [hθ.1,hθ.2]

theorem width_zero : Tendsto width atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (n:=3) (by decide)),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact inv_pos.mpr (pow_pos hx 3)

/-- Inequality (3.1). -/
theorem estimate_3_1 (hθ : θ ∈ Ioo (π/2) π) (hb : 1 < b)
    (hd : phi θ + width b < 0) (hψ : ψ ∈ Icc (phi θ) (phi θ + width b)) :
    ‖stretch b (circle ψ)‖ ≤ ‖stretch b (circle (phi θ))‖ := by
  have ha := phi_range hθ
  have hψ' : ψ ∈ Ioo (-(π/2)) 0 := ⟨ha.1.trans_le hψ.1,hψ.2.trans_lt hd⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← g_eq,← g_eq]
  exact (g_decreasing hb).antitoneOn ha hψ' hψ.1

def upper (θ b : ℝ) :=
  shift θ b * sin (phi θ + width b) + ‖stretch b (circle (phi θ))‖

theorem support_upper (hθ : θ ∈ Ioo (π/2) π) (hb : 1 < b)
    (hd : phi θ + width b < 0) (hψ : ψ ∈ Icc (phi θ) (phi θ + width b)) :
    support θ b (circle ψ) ≤ upper θ b := by
  have hc := (shift_range hθ (by linarith : 0 < b)).1
  rw [support,circle_z,upper]
  exact add_le_add (mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
    ((phi_range hθ).1.le.trans hψ.1) (by linarith [pi_pos]) hψ.2) hc.le)
    (estimate_3_1 hθ hb hd hψ)

end CapillaryBS.Oblique
