import CapillaryBS.PolarBody

/-! # The radial integral of the Jacobian of the translated coordinates -/

noncomputable section
open Real Set MeasureTheory Filter Topology CapillaryLp.Steiner CapillaryBS.Dual
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS.Polar
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

variable {h : E (n+1) → ℝ} {u : E (n+1)} {r : ℝ}

theorem ray_Iic (k : ℕ) (r : Ray) :
    Measure.volumeIoiPow k (Iic r) = ENNReal.ofReal ((r:ℝ)^(k+1)/(k+1:ℝ)) := by
  have : NullSingletonClass (Measure.volumeIoiPow k) := by
    refine ⟨fun t => ?_⟩
    unfold Measure.volumeIoiPow
    apply withDensity_absolutelyContinuous
    rw [comap_subtypeVal_apply measurableSet_Ioi,image_singleton,measure_singleton]
  rw [← measure_congr Iio_ae_eq_Iic,Measure.volumeIoiPow_apply_Iio]

theorem ratio_ray (c : ℝ) (hu : ‖u‖ = 1) (hr : 0 < r) :
    ratio c (r • u) = 1-c*z u := by
  rw [ratio,z_smul,norm_smul,Real.norm_of_nonneg hr.le,hu,mul_one]
  field_simp

def radialWeight (c : ℝ) (h : E (n+1) → ℝ) : E (n+1) → ℝ≥0∞ :=
  (radialDomain c h).indicator (fun y => ENNReal.ofReal (ratio c y))

def density (c : ℝ) (h : E (n+1) → ℝ) (u : E (n+1)) :=
  (1-c*z u)^(n+2) / h u^(n+1) / (n+1:ℝ)

theorem measurable_weight (c : ℝ) (hh : Measurable h) : Measurable (radialWeight c h) := by
  have hm : Measurable (ratio (n:=n) c) :=
    measurable_const.sub ((measurable_const.mul (z_cont n).measurable).div measurable_norm)
  exact hm.ennreal_ofReal.indicator (measurable_radialDomain c hh)

theorem density_eq (c : ℝ) (h : E (n+1) → ℝ) (u : E (n+1)) :
    density c h u = (1-c*z u) * (radius c h u ^ (n+1)/(n+1:ℝ)) := by
  rw [density,radius,div_pow,pow_succ (1-c*z u) (n+1)]
  ring

theorem radial_integral (hc : |c| < 1) (hu : ‖u‖ = 1) (hp : c ≤ z u → 0 < h u) :
    (∫⁻ t : Ray, radialWeight c h ((t:ℝ) • u) ∂Measure.volumeIoiPow n) =
      {w | c ≤ z w}.indicator (fun w => ENNReal.ofReal (density c h w)) u := by
  classical
  by_cases hz : c ≤ z u
  · have hr := radius_pos_abs hc hu (hp hz)
    let s : Ray := ⟨radius c h u,hr⟩
    have he : (fun t : Ray => radialWeight c h ((t:ℝ) • u)) =
        (Iic s).indicator (fun _ => ENNReal.ofReal (1-c*z u)) := by
      ext t
      simp only [radialWeight,indicator,radialDomain_smul c h hu t.2,hz,true_and,
        ratio_ray c hu t.2,mem_Iic]
      rfl
    rw [he,lintegral_indicator measurableSet_Iic,setLIntegral_const,ray_Iic,
      indicator_of_mem (show u ∈ {w | c ≤ z w} from hz),density_eq,
      ENNReal.ofReal_mul (weight_pos_abs hc hu).le]
  have he (t : Ray) : (t:ℝ) • u ∉ radialDomain c h :=
    fun ht => hz ((radialDomain_smul c h hu t.2).mp ht).1
  simp [radialWeight,he,hz]

end CapillaryBS.Polar
