import CapillaryBS.Gaussian
import CapillaryBS.Symmetry
import CapillaryBS.Legendre
import CapillaryBS.PolarLevel

/-! # The volume factors in the proof of (2.4) -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryLp.Steiner CapillaryBS.Dual
variable {K : ConvexBody (E (n+1))}

def factor (n : ℕ) := radialConstant n * (n+1:ℝ) / 2^n

theorem factor_pos (n : ℕ) : 0 < factor n := by
  have := radial_pos n
  unfold factor
  positivity

theorem mass_gauge (h0 : (0:E (n+1)) ∈ interior (K:Set _)) (hs : Unconditional K) :
    mass (potential K) = factor n * (volume.real (K : Set (E (n+1))) / 2) := by
  let g := gauge (K : Set (E (n+1)))
  have hg : Continuous g := body_gauge_cont h0
  have H := gaussian (w:=fun _ => 1) hg (fun _ hu => body_gauge_pos h0 (sphere_ne hu))
    (fun t ht x => gauge_smul_of_nonneg ht.le x) measurable_const (fun _ => zero_le_one)
    (fun _ _ _ => rfl)
  simp only [one_mul] at H
  have M : Measurable (fun x => exp (-(g x^2/2))) := by fun_prop
  have D := split_real M (fun x => (exp_pos _).le) Finset.univ
    (fun i _ x => by
      have hh : g (refl i x) = g x := hs.gauge_eq h0 (refl_abs i x)
      rw [hh])
  rw [H,Finset.card_univ,Fintype.card_fin,show quadrant Finset.univ = pos (n+1) by
    ext x; simp [quadrant,pos]] at D
  rw [volume_gauge h0,factor]
  change (∫ x in pos (n+1), exp (-(g x^2/2))) = _
  apply mul_left_cancel₀ (show (2:ℝ)^(n+1) ≠ 0 by positivity)
  rw [← D]
  unfold g
  field_simp
  ring

def upper (c : ℝ) : Set (E (n+1)) := {x | c * ‖x‖ < z x}

theorem upper_meas (c : ℝ) (n : ℕ) : MeasurableSet (upper (n:=n) c) :=
  (isOpen_lt (continuous_const.mul continuous_norm) (z_cont n)).measurableSet

theorem upper_scale (c : ℝ) {t : ℝ} (ht : 0 < t) (u : E (n+1)) :
    t • u ∈ upper c ↔ u ∈ upper c := by
  change c * ‖t • u‖ < z (t • u) ↔ c * ‖u‖ < z u
  rw [z_smul,norm_smul,Real.norm_of_nonneg ht.le,mul_left_comm,mul_lt_mul_iff_right₀ ht]

theorem jac_scale (c : ℝ) {t : ℝ} (ht : 0 < t) (u : E (n+1)) :
    jac c (t • u) = jac c u := by
  rw [jac,jac,z_smul,norm_smul,Real.norm_of_nonneg ht.le,mul_left_comm c t,
    mul_div_mul_left _ _ ht.ne']

theorem jac_meas (n : ℕ) (c : ℝ) : Measurable (@jac n c) :=
  (measurable_const.sub ((measurable_const.mul (z_cont n).measurable).div
    measurable_norm)).pow_const _

theorem jac_nn (hc : 0 < c) (h1 : c < 1) (u : E (n+1)) : 0 ≤ jac c u := by
  by_cases hu : u = 0
  · simp [hu,jac]
  exact (jac_pos hc h1 (norm_pos_iff.mpr hu)).le

theorem norm_abs_eq {x y : E d} (he : ∀ i, |x i|=|y i|) : ‖x‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,norm_sq]
  exact Finset.sum_congr rfl fun i _ => by rw [← sq_abs,he,sq_abs]

theorem angular_upper (hc : 0 < c) (h1 : c < 1) (h : E (n+1) → ℝ) :
    (∫ u in upper c, jac c u / h u ^ (n+1) ∂angular (E (n+1))) =
      capIntegral c h * (n+1:ℝ) := by
  have he : upper c =ᵐ[angular (E (n+1))] {u | c ≤ z u} := by
    have H : ∀ᵐ u ∂angular (E (n+1)), z u ≠ c := by
      simpa only [ae_iff,not_not] using Polar.angular_level_null (n:=n) hc h1
    filter_upwards [angular_sphere,H] with x hx hx'
    change c*‖x‖ < z x ↔ c ≤ z x
    rw [hx,mul_one,lt_iff_le_and_ne,and_iff_left hx'.symm]
  rw [Measure.restrict_congr_set he,capIntegral,div_mul_cancel₀ _ (by positivity)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae angular_sphere] with u hu
  rw [jac,hu,div_one]

end CapillaryBS
