import CapillaryBS.Diagonal
import CapillaryBS.CapMass

/-! # The general volume inequality (2.4) -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

variable {K : ConvexBody (E (n+1))}

theorem inequality_24 (hc : 0 < c) (h1 : c < 1)
    (h0 : (0:E (n+1)) ∈ interior (K:Set _)) (hs : Unconditional K) :
    volume.real (K : Set (E (n+1))) / 2 * capIntegral c K.innerSupportFun ≤
      (volume.real (unitCap (n:=n) c))^2 ∧
    (volume.real (K : Set (E (n+1))) / 2 * capIntegral c K.innerSupportFun =
      (volume.real (unitCap (n:=n) c))^2 →
      ∃ w, ∀ x ∈ pos (n+1), potential K x = V c (diag (ex w) x)) := by
  have H := body_functional hc h1 h0
  rw [mass_gauge h0 hs,mass_dual hc h1 h0 hs,mass_model n hc h1,
    mul_pow,mul_mul_mul_comm (factor n) _ (factor n),← sq,
    mul_le_mul_iff_right₀ (sq_pos_of_pos (factor_pos n)),
    mul_right_inj' (sq_pos_of_pos (factor_pos n)).ne'] at H
  exact H

theorem generalBound (n : ℕ) (hc : 0 < c) (h1 : c < 1) : GeneralBound n c :=
  fun _ h0 hs => (inequality_24 hc h1 h0 hs).1

theorem cos_acute_lt {θ : ℝ} (h : 0 < θ ∧ θ < π/2) : cos θ < 1 :=
  by
    have H := Real.strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le)
      (show θ ∈ Icc 0 π from ⟨h.1.le,by linarith [h.2,pi_pos]⟩) h.1
    rwa [Real.cos_zero] at H

/-- Theorem 1.1, first assertion. As in the paper K is a convex body
with nonempty interior. The origin belongs to its interior by symmetry. -/
theorem theorem_1_1_general {θ : ℝ} (hθ : 0 < θ ∧ θ < π/2)
    (hi : (interior (K : Set (E (n+1)))).Nonempty) (hs : Unconditional K) :
    volume.real (K : Set (E (n+1))) / (2*(n+1:ℝ)) *
      (∫ u in {u | cos θ ≤ z u}, (1-cos θ*z u)^(n+2) / K.innerSupportFun u^(n+1)
        ∂CapillaryLp.Steiner.angular (E (n+1))) ≤
      (volume.real (unitCap (n:=n) (cos θ)))^2 := by
  have hc := Real.cos_pos_of_mem_Ioo (show θ ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hθ.1,pi_pos], hθ.2⟩)
  have H := generalBound n hc (cos_acute_lt hθ) K (hs.center hi) hs
  rw [capIntegral] at H
  convert H using 1
  field_simp

end CapillaryBS
