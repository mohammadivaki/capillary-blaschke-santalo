import CapillaryBS.PolarModel
import CapillaryBS.PolarRay

/-! # The capillary polar volume formula -/

noncomputable section
open Real Set MeasureTheory Filter Topology CapillaryLp.Steiner CapillaryBS.Dual
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS.Polar
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

variable {h : E (n+1) → ℝ}

theorem volume_radial (hc : |c| < 1) (hh : Measurable h) :
    volume (body c h) = ∫⁻ y in ({0}ᶜ : Set (E (n+1))), radialWeight c h y := by
  have hm := measurable_radialDomain c hh
  have hd : ∀ y ∈ radialDomain c h, HasFDerivWithinAt (shift c) (dshift c y) (radialDomain c h) y :=
    fun _ hy => (shift_diff c hy.1).hasFDerivWithinAt
  have hs : radialDomain c h ⊆ ({0}ᶜ : Set (E (n+1))) := fun _ hy => norm_pos_iff.mp hy.1
  rw [volume_body_image,← lintegral_abs_det_fderiv_eq_addHaar_image volume hm hd
    (shift_injective hc).injOn,radialWeight,lintegral_indicator hm,Measure.restrict_restrict hm,
    inter_eq_left.mpr hs]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hm] with y hy
  rw [det_dshift,abs_of_pos (ratio_pos_abs hc hy.1)]

theorem volume_angular (hc : |c| < 1) (hh : Measurable h)
    (hp : ∀ u, ‖u‖ = 1 → c ≤ z u → 0 < h u) :
    volume (body c h) = ∫⁻ u in {u | c ≤ z u}, ENNReal.ofReal (density c h u)
      ∂angular (E (n+1)) := by
  have hm : MeasurableSet {u : E (n+1) | c ≤ z u} :=
    measurableSet_le measurable_const (z_cont n).measurable
  rw [volume_radial hc hh,lintegral_radial (measurable_weight c hh),
    finrank_euclideanSpace_fin,Nat.add_sub_cancel,← lintegral_indicator hm]
  exact lintegral_congr_ae (angular_sphere.mono (fun u hu => radial_integral hc hu (hp u hu)))

theorem volume_body_abs (hc : |c| < 1) (hh : Continuous h)
    (hp : ∀ u, ‖u‖ = 1 → c ≤ z u → 0 < h u) :
    volume.real (body c h) = capIntegral c h := by
  have hm : MeasurableSet {u : E (n+1) | c ≤ z u} :=
    measurableSet_le measurable_const (z_cont n).measurable
  have hd : Measurable (density c h) :=
    (((measurable_const.sub (measurable_const.mul (z_cont n).measurable)).pow_const
      (n+2)).div (hh.measurable.pow_const (n+1))).div measurable_const
  have hn : 0 ≤ᵐ[(angular (E (n+1))).restrict {u | c ≤ z u}] density c h := by
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae angular_sphere] with u hu he
    have := weight_pos_abs hc he
    have := hp u he hu
    change 0 ≤ (1-c*z u)^(n+2) / h u^(n+1) / (n+1:ℝ)
    positivity
  rw [measureReal_def,volume_angular hc hh.measurable hp,← integral_eq_lintegral_of_nonneg_ae hn
    hd.aestronglyMeasurable,capIntegral,← integral_div]
  rfl

theorem volume_body (hc : 0 < c) (h1 : c < 1) (hh : Continuous h)
    (hp : ∀ u, ‖u‖ = 1 → 0 < h u) :
    volume.real (body c h) = capIntegral c h :=
  volume_body_abs (by rwa [abs_of_pos hc]) hh (fun u hu _ => hp u hu)

theorem volume_unitCap (hc : 0 < c) (h1 : c < 1) :
    volume.real (unitCap (n:=n) c) = capIntegral c (fun u : E (n+1) => 1-c*z u) := by
  rw [← body_model hc h1]
  exact volume_body hc h1 (continuous_const.sub (continuous_const.mul (z_cont n)))
    (fun _ hu => weight_pos hc h1 hu)

end CapillaryBS.Polar
