import CapillaryBS.DualGradient

/-! # The change of variables in Theorem 1.1, p. 8 -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

theorem jac_pos (hc : 0 < c) (h1 : c < 1) (hy : 0 < ‖y‖) : 0 < jac c y :=
  pow_pos (ratio_pos hc h1 hy) _

private theorem transformed (hc : 0 < c) (h1 : c < 1) (g : E (n+1) → ℝ) :
    EqOn (fun y => |(fderiv ℝ (F c) y).det| • g (DV c (F c y)))
      (fun y => jac c y * g y) (sector c) := by
  intro y hy
  have hn := norm_pos_z (sector_upper hc hy.2)
  dsimp only
  rw [det_F hc h1 hn,abs_of_pos (jac_pos hc h1 hn),DV_F_sector hc h1 hy,smul_eq_mul]

theorem integrableOn_DV (hc : 0 < c) (h1 : c < 1) (g : E (n+1) → ℝ) :
    IntegrableOn (fun x => g (DV c x)) (pos (n+1)) ↔
      IntegrableOn (fun y => jac c y * g y) (sector c) := by
  have hm := (open_sector c n).measurableSet
  have hd : ∀ y ∈ sector (n := n) c, HasFDerivWithinAt (F c) (fderiv ℝ (F c) y) (sector c) y :=
    fun y hy => ((smooth_F c (norm_pos_z (sector_upper hc hy.2))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [← (bijOn_F hc h1).image_eq,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd (bijOn_F hc h1).injOn]
  exact integrableOn_congr_fun (transformed hc h1 g) hm

theorem integral_DV (hc : 0 < c) (h1 : c < 1) (g : E (n+1) → ℝ) :
    (∫ x in pos (n+1), g (DV c x)) = ∫ y in sector c, jac c y * g y := by
  have hm := (open_sector c n).measurableSet
  have hd : ∀ y ∈ sector (n := n) c, HasFDerivWithinAt (F c) (fderiv ℝ (F c) y) (sector c) y :=
    fun y hy => ((smooth_F c (norm_pos_z (sector_upper hc hy.2))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [← (bijOn_F hc h1).image_eq,
    integral_image_eq_integral_abs_det_fderiv_smul volume hm hd (bijOn_F hc h1).injOn]
  exact setIntegral_congr_fun hm (transformed hc h1 g)

end CapillaryBS.Dual
