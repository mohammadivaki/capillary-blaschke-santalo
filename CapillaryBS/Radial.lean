import CapillaryBS.Statement

/-! # The common radial integral on pp. 8–9 -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryLp.Steiner

theorem spherical {f : E (n+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, f v) = ∫⁻ u, ∫⁻ t : Ray, f ((t:ℝ) • u)
      ∂Measure.volumeIoiPow n ∂angular (E (n+1)) := by
  have H := lintegral_radial hf
  have hn : ∀ᵐ v : E (n+1), v ∈ ({0}ᶜ : Set (E (n+1))) := by simp [ae_iff]
  rw [Measure.restrict_eq_self_of_ae_mem hn] at H
  simpa [E] using H

def radialConstant (n : ℕ) := ∫ t : ℝ in Ioi 0, t^n * exp (-(t^2/2))

theorem radial_int (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t^n * exp (-((t*b)^2/2))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -(1:ℝ) < (n:ℝ) by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
    (show (0:ℝ) < 2 by norm_num) (show 0 < b^2/2 by positivity)
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  convert h using 1
  ext t
  ring_nf

theorem radial_pos (n : ℕ) : 0 < radialConstant n := by
  have h : IntegrableOn (fun t : ℝ => t^n * exp (-(t^2/2))) (Ioi 0) := by
    simpa using radial_int n one_pos
  apply (integral_pos_iff_support_of_nonneg_ae _ h).mpr
  · have hs : Ioi (0:ℝ) ⊆ Function.support (fun t : ℝ => t^n * exp (-(t^2/2))) := by
      intro t ht
      change 0 < t at ht
      exact (show 0 < t^n * exp (-(t^2/2)) by positivity).ne'
    rw [Measure.restrict_apply' measurableSet_Ioi, inter_eq_right.mpr hs]
    exact isOpen_Ioi.measure_pos _ nonempty_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg (le_of_lt ht) _) (exp_pos _).le

theorem radial_scale (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0, t^n * exp (-((t*b)^2/2))) = radialConstant n / b^(n+1) := by
  have h := integral_comp_mul_right_Ioi (fun t : ℝ => t^n * exp (-(t^2/2))) 0 hb
  simp only [zero_mul,smul_eq_mul] at h
  calc
    _ = ∫ t : ℝ in Ioi 0, ((t*b)^n * exp (-((t*b)^2/2))) / b^n := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp
      rw [mul_pow t b n]
      field_simp
    _ = _ := by
      rw [integral_div,h,radialConstant,pow_succ]
      field_simp

theorem radial_ray (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫⁻ t : Ray, ENNReal.ofReal (exp (-(((t:ℝ)*b)^2/2))) ∂Measure.volumeIoiPow n) =
    ENNReal.ofReal (radialConstant n / b^(n+1)) := by
  rw [← radial_scale n hb, ofReal_integral_eq_lintegral_ofReal (radial_int n hb) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg (le_of_lt ht) _) (exp_pos _).le)]
  rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (by fun_prop),← lintegral_subtype_comap measurableSet_Ioi]
  refine lintegral_congr fun t => ?_
  rw [Pi.mul_apply,ENNReal.ofReal_mul (pow_nonneg t.property.le _)]

end CapillaryBS
