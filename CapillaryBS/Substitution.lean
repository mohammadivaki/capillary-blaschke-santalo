import CapillaryBS.DualMongeAmpere
import CapillaryBS.Dual

/-! # Substitution by the two gradients in the proof of (2.4) -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

namespace Dual

theorem inverse_determinant (hc : 0 < c) (h1 : c < 1)
    {y : E (n+1)} (hy : y ∈ sector c) :
    (fderiv ℝ (F c) y).det = jac c y := by
  have hp := sector_upper hc hy.2
  have hcap : y ∈ caps c := by
    change c*‖y‖ < |z y|
    rw [abs_of_pos hp]; exact hy.2
  have H := (lemma_2_2 hc h1).2.2.2.1 y hcap
  rw [gradient_Vstar hc h1,(eq_upper hy.2).fderiv_eq,abs_of_pos hp] at H
  exact H

theorem gradient_substitution (hc : 0 < c) (h1 : c < 1) (g : E (n+1) → ℝ) :
    (∫ x in pos (n+1), g (DV c x)) = ∫ y in sector c, jac c y * g y := by
  have H := lemma_2_3 (n:=n) hc h1
  have hi : ContDiffOn ℝ ∞ (F (n:=n) c) (sector c) := by
    have hg := H.2.2.1
    rw [gradient_Vstar hc h1] at hg
    exact hg.congr (fun _ hy => (G_upper hy.2).symm)
  have hm := (open_sector c n).measurableSet
  have hd : ∀ y ∈ sector (n:=n) c, HasFDerivWithinAt (F c) (fderiv ℝ (F c) y) (sector c) y :=
    fun y hy => ((hi.contDiffAt ((open_sector c n).mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have he (y) (hy : y ∈ sector (n:=n) c) : DV c (F c y) = y := by
    have hr := H.2.2.2.2.1 hy
    change gradient (V c) (gradient (Vstar c) y) = y at hr
    rwa [gradient_Vstar hc h1,G_upper hy.2,(DV_grad hc h1 (maps_F hc h1 hy)).gradient] at hr
  rw [← (bijOn_F hc h1).image_eq,
    integral_image_eq_integral_abs_det_fderiv_smul volume hm hd (bijOn_F hc h1).injOn]
  refine setIntegral_congr_fun hm fun y hy => ?_
  rw [inverse_determinant hc h1 hy,abs_of_pos (jac_pos hc h1
    (norm_pos_z (sector_upper hc hy.2))),he y hy,smul_eq_mul]

end Dual
end CapillaryBS
