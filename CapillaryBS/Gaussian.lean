import CapillaryBS.Radial
import CapillaryBS.Body
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryLp.Steiner
/-- Polar coordinates with a weight constant along each ray. -/
theorem gaussian {g w : E (n+1) → ℝ}
    (cg : Continuous g) (mg : ∀ u, ‖u‖ = 1 → 0 < g u)
    (sg : ∀ (t:ℝ), 0 < t → ∀ u, g (t • u) = t * g u)
    (mw : Measurable w) (pw : ∀ u, 0 ≤ w u)
    (sw : ∀ (t:ℝ), 0 < t → ∀ u, w (t • u) = w u) :
    (∫ v, w v * exp (-(g v ^ 2 / 2))) =
      radialConstant n * ∫ u, w u / g u ^ (n+1) ∂angular (E (n+1)) := by
  have mf : Measurable (fun v => w v * exp (-(g v ^ 2 / 2))) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => mul_nonneg (pw x) (exp_pos _).le) mf.aestronglyMeasurable,
    spherical (by fun_prop)]
  have pn : ∀ᵐ u ∂angular (E (n+1)), 0 ≤ w u / g u ^ (n+1) := by
    filter_upwards [angular_sphere] with u hu
    exact div_nonneg (pw _) (pow_nonneg (mg _ hu).le _)
  rw [integral_eq_lintegral_of_nonneg_ae pn (mw.div (cg.measurable.pow_const _)).aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (radial_pos n).le,← ENNReal.toReal_mul,← lintegral_const_mul'
      _ _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [angular_sphere] with u hu
  have wt (t : Ray) := sw _ t.property u
  have gt (t : Ray) := sg _ t.property u
  simp only [wt,gt,ENNReal.ofReal_mul (pw _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, radial_ray n (mg u hu),
    ← ENNReal.ofReal_mul (pw _),← ENNReal.ofReal_mul (radial_pos n).le]
  congr 1
  ring

variable {K : ConvexBody (E (n+1))}

theorem sphere_ne {u : E d} (hu : ‖u‖ = 1) : u ≠ 0 :=
  norm_pos_iff.mp (by rw [hu]; exact one_pos)

theorem volume_gauge (h0 : (0:E (n+1)) ∈ interior (K:Set (E (n+1)))) :
    volume.real (K : Set (E (n+1))) =
      (∫ u, 1 / gauge (K : Set (E (n+1))) u ^ (n+1) ∂angular (E (n+1))) / (n+1:ℝ) := by
  let S : Set (E (n+1)) := interior (K : Set (E (n+1)))
  let g := gauge (K : Set (E (n+1)))
  have he : (K : Set (E (n+1))) =ᵐ[volume] S := by
    have H : ∀ᵐ x ∂volume, x ∉ frontier (K:Set (E (n+1))) := by
      simpa only [ae_iff,not_not, ofPred_mem_eq] using K.convex.addHaar_frontier volume
    filter_upwards [H] with x hx
    exact ⟨fun h => by by_contra ht; exact hx ⟨subset_closure h,ht⟩,
      fun h => interior_subset h⟩
  have hm : MeasurableSet S := isOpen_interior.measurableSet
  have hc : Continuous g := body_gauge_cont h0
  have hn : ∀ᵐ u ∂angular (E (n+1)), 0 ≤ (1 / g u ^ (n+1)) / (n+1:ℝ) := by
    filter_upwards [angular_sphere] with u hu
    have hp : 0 < g u := body_gauge_pos h0 (sphere_ne hu)
    positivity
  have mf : Measurable (fun u => (1 / g u ^ (n+1)) / (n+1:ℝ)) :=
    (measurable_const.div (hc.measurable.pow_const _)).div_const _
  rw [Measure.real, measure_congr he,← setLIntegral_one,← lintegral_indicator hm,
    spherical (measurable_const.indicator hm),← integral_div,
    integral_eq_lintegral_of_nonneg_ae hn mf.aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [angular_sphere] with u hu
  have hp : 0 < g u := body_gauge_pos h0 (sphere_ne hu)
  let b : Ray := ⟨(g u)⁻¹, inv_pos.mpr hp⟩
  have hu' (t : Ray) : (t:ℝ) • u ∈ S ↔ t ∈ Iio b := by
    change _ ∈ interior (K:Set (E (n+1))) ↔ (t:ℝ) < (g u)⁻¹
    rw [← gauge_lt_one_iff_mem_interior K.convex (mem_interior_iff_mem_nhds.mp h0),
      gauge_smul_of_nonneg t.property.le,smul_eq_mul,← one_div,lt_div_iff₀ hp]
  have hw : (fun t : Ray => S.indicator (fun _ => (1:ℝ≥0∞)) ((t:ℝ) • u)) =
      (Iio b).indicator (fun _ => 1) := by
    ext t
    simp only [Set.indicator,hu']
  rw [hw,lintegral_indicator measurableSet_Iio,setLIntegral_one,Measure.volumeIoiPow_apply_Iio]
  simp only [b,inv_pow,one_div,g]

end CapillaryBS
