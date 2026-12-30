import CapillaryBS.ObliqueAngles

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.Oblique
open CapillaryBS.Dual
set_option maxHeartbeats 1500000

variable {n : ℕ} {θ b c t ψ : ℝ}
theorem eta_one (θ : ℝ) : Tendsto (eta θ) atTop (𝓝 1) := by
  have h : Tendsto (fun b : ℝ => (1 + tan θ^2 * (b^4)⁻¹)) atTop (𝓝 1) := by
    have h' := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (tendsto_pow_atTop (n:=4) (by decide))
    simpa using (h'.const_mul (tan θ^2)).const_add 1
  have hl := h.sqrt.inv₀ (by simp)
  rw [sqrt_one,inv_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have he : 1 + tan θ^2 * (x^4)⁻¹ = (x^4 + tan θ^2) / (x^2)^2 := by field_simp
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), inv_div]
  rfl

theorem upper_eq (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) :
    b^2 * upper θ b = eta θ b * ((width b)⁻¹ * (sin (phi θ + width b) - sin (phi θ)) -
      cos θ * tan θ^2 * b⁻¹) := by
  have hc : z (circle (phi θ)) = cos θ := sin_pi_div_two_sub θ
  have hd := denom_pos θ hb
  rw [upper,norm_at_rim hθ hb (circle_norm _) hc,show sin (phi θ) = cos θ from hc,
    eta,shift,width,inv_inv]
  field_simp
  linear_combination -cos θ * denom_sq θ b

/-- The leading term on p. 14, from the difference quotient of the sine. -/
theorem upper_asymptotic (hθ : θ ∈ Ioo (π/2) π) :
    Tendsto (fun b => b^2 * upper θ b) atTop (𝓝 (sin θ)) := by
  have h := (hasDerivAt_sin (phi θ)).tendsto_slope_zero_right.comp width_zero
  have h' := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (cos θ * tan θ^2)
  have he := (eta_one θ).mul (h.sub h')
  rw [mul_zero,sub_zero,one_mul,show cos (phi θ) = sin θ from cos_pi_div_two_sub θ] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (upper_eq hθ hx).symm

theorem polar_area (hθ : θ ∈ Ioo (π/2) π) :
    ∀ᶠ b : ℝ in atTop, b * (sin θ ^ 4 / 8) ≤ volume.real (polar (cos θ) (support θ b)) := by
  have hp := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1,pi_pos] : 0 < θ) hθ.2
  have ha := phi_range hθ
  have hw : Tendsto width atTop (𝓝 0) := width_zero.mono_right nhdsWithin_le_nhds
  filter_upwards [eventually_gt_atTop (1:ℝ), hw.eventually (gt_mem_nhds (neg_pos.mpr ha.2)),
    (upper_asymptotic hθ).eventually (gt_mem_nhds (show sin θ < 2 * sin θ by linarith))]
    with b hb hd hu
  have hb' : 0 < b := by linarith
  have hd' : phi θ + width b < 0 := by linarith
  let R := b^2 * sin θ / 2
  have hψ : ∀ ψ ∈ Icc (phi θ) (phi θ + width b), circle ψ ∈ arc 1 (cos θ) := by
    intro ψ hψ
    refine ⟨circle_norm _,?_⟩
    rw [circle_z,← sin_pi_div_two_sub θ]
    exact sin_le_sin_of_le_of_le_pi_div_two ha.1.le (by linarith [hψ.2,pi_pos]) hψ.1
  have hsub : Icc (phi θ) (phi θ + width b) ⊆ Icc (-(π/2)) (π/2) :=
    Icc_subset_Icc ha.1.le (by linarith [pi_pos])
  have hs : ∀ ψ ∈ Icc (phi θ) (phi θ + width b), R * support θ b (circle ψ) ≤ 1 - cos θ^2 := by
    intro ψ hψ
    have hu' := (mul_le_mul_of_nonneg_left (support_upper hθ hb hd' hψ)
      (sq_nonneg b)).trans hu.le
    unfold R
    nlinarith only [mul_le_mul_of_nonneg_left hu' hp.le,sin_sq_add_cos_sq θ]
  refine le_trans ?_ (polar_area_lower (cos_range hθ) (support_continuous θ b)
    (fun u hu => support_pos hθ hb' hu.1) (show 0 ≤ R by unfold R; positivity)
    (show 0 ≤ width b by unfold width; positivity) hψ hsub hs)
  rw [← eq_sub_iff_add_eq.mpr (sin_sq_add_cos_sq θ),width]
  unfold R
  field_simp
  norm_num

/-- Example 2. The area product tends to infinity for every fixed obtuse angle. -/
theorem product_tendsto (hθ : θ ∈ Ioo (π/2) π) :
    Tendsto (fun b => volume.real (ellipse θ b) * volume.real (polar (cos θ) (support θ b)))
      atTop atTop := by
  have hp := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1,pi_pos] : 0 < θ) hθ.2
  have hdiv : Tendsto (fun b : ℝ => π/2 * (b * (sin θ ^ 4 / 8))) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (Tendsto.atTop_mul_const (by positivity) tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [eventually_gt_atTop (0:ℝ),polar_area hθ] with b hb h
  exact mul_le_mul (ellipse_area hθ hb) h (by positivity) measureReal_nonneg

end CapillaryBS.Oblique
