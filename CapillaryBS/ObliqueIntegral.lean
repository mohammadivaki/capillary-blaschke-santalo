import CapillaryBS.Oblique
import CapillaryLp.Sector
import CapillaryBS.Symmetry

/-! # Example 2. Restriction of the polar integral to the short arc on pp. 13–14 -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.Oblique
open CapillaryBS.Dual CapillaryLp.Steiner
variable {θ b c a d : ℝ}

theorem circular_arc_compact (a d : ℝ) : IsCompact (circle '' Icc a (a+d)) := by
  apply isCompact_Icc.image
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (show Continuous (fun t : ℝ => ![cos t,sin t]) from continuous_pi ?_)
  intro i
  fin_cases i
  · exact continuous_cos
  · exact continuous_sin

theorem origin_sector (p : ℝ × ℝ) :
    plane (p.1 • circle p.2) = sectorMap 0 p := by
  simpa only [ray,zero_smul,sub_zero] using plane_ray 0 p

theorem origin_sector_inj (ha : Icc a (a+d) ⊆ Icc (-(π/2)) (π/2)) :
    InjOn (sectorMap 0) (Ioo 0 1 ×ˢ Icc a (a+d)) := by
  intro p hp q hq he
  rw [← origin_sector,← origin_sector] at he
  have hh := plane.injective he
  have hm := congrArg norm hh
  rw [norm_smul,norm_smul,circle_norm,circle_norm,Real.norm_of_nonneg hp.1.1.le,
    Real.norm_of_nonneg hq.1.1.le,mul_one,mul_one] at hm
  rw [hm] at hh
  exact Prod.ext hm (strictMonoOn_sin.injOn (ha hp.2) (ha hq.2)
    (congrArg z (smul_right_injective _ hq.1.1.ne' hh)))

theorem origin_sector_area (hd : 0 ≤ d)
    (ha : Icc a (a+d) ⊆ Icc (-(π/2)) (π/2)) :
    volume.real (sectorMap 0 '' (Ioo 0 1 ×ˢ Icc a (a+d))) = d / 2 := by
  have hj := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Ioo.prod measurableSet_Icc) (fun p _ => (sector_deriv 0 p).hasFDerivWithinAt)
    (origin_sector_inj ha) (fun _ => (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one,sector_det,zero_mul,sub_zero] at hj
  rw [hj]
  refine Eq.trans ?_ ((setIntegral_prod_mul (μ:=volume) (ν:=volume) (fun r : ℝ => r)
    (fun _ : ℝ => (1:ℝ)) (Ioo 0 1) (Icc a (a+d))).trans ?_)
  · refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Icc) fun p hp => ?_
    rw [abs_of_pos hp.1.1,mul_one]
  · rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
      integral_id,setIntegral_const,smul_eq_mul,Real.volume_real_Icc,add_sub_cancel_left,
      max_eq_left hd]
    ring

/-- Spherical Lebesgue measure in the angular coordinate ψ. -/
theorem angular_arc (hd : 0 ≤ d) (ha : Icc a (a+d) ⊆ Icc (-(π/2)) (π/2)) :
    (angular (E 2)).real (circle '' Icc a (a+d)) = d := by
  have hm := (measurableSet_Ioo.prod measurableSet_Icc).image_of_continuousOn_injOn
    (fun p _ => (sector_deriv 0 p).continuousAt.continuousWithinAt) (origin_sector_inj ha)
  have he : plane ⁻¹' (sectorMap 0 '' (Ioo 0 1 ×ˢ Icc a (a+d))) =
      CapillaryLp.Steiner.sector 1 (circle '' Icc a (a+d)) := by
    ext x
    constructor
    · rintro ⟨p,hp,hx⟩
      rw [← plane.injective ((origin_sector p).trans hx),sector_smul (circle_norm _) hp.1.1]
      exact ⟨hp.1.2,mem_image_of_mem circle hp.2⟩
    · rintro ⟨hx,hh,t,ht,he⟩
      refine ⟨(‖x‖,t),⟨⟨hx,hh⟩,ht⟩,?_⟩
      rw [← origin_sector]
      change plane (‖x‖ • circle t) = _
      rw [he,norm_smul_unit]
  have hv := origin_sector_area hd ha
  rw [Measure.real_def,← plane_volume.measure_preimage hm.nullMeasurableSet,he,
    sector_volume one_pos (circular_arc_compact a d).measurableSet,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,coeff_real zero_le_one] at hv
  norm_num at hv
  rw [Measure.real_def]
  linarith only [hv]

private abbrev flip : E 2 →L[ℝ] E 2 := refl 0

private theorem flip_left (u : E 2) : flip u 0 = -u 0 := by simp [flip,refl_apply]

private theorem flip_z (u : E 2) : z (flip u) = z u := by
  change refl 0 u 1 = u 1
  simp [refl_apply]

private theorem flip_norm (u : E 2) : ‖flip u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane_norm,plane_norm,flip_left,neg_sq]
  exact congrArg (fun y => u 0 ^ 2 + y ^ 2) (flip_z u)

private theorem flip_preserving : MeasurePreserving flip (angular (E 2)) (angular (E 2)) := by
  refine ⟨flip.continuous.measurable,?_⟩
  ext s hs
  have he : CapillaryLp.Steiner.sector 1 (flip ⁻¹' s) =
      flip ⁻¹' CapillaryLp.Steiner.sector 1 s := by
    ext x
    simp only [Set.mem_preimage,CapillaryLp.Steiner.sector,mem_ofPred_eq,CapillaryLp.Steiner.unit,
      flip_norm,map_smul]
  rw [Measure.map_apply flip.continuous.measurable hs]
  apply (ENNReal.mul_right_inj (coeff_pos one_pos (Module.finrank ℝ (E 2) - 1)).ne'
    (coeff_ne_top _ _)).mp
  rw [← sector_volume one_pos (flip.continuous.measurable hs),← sector_volume one_pos hs,he]
  exact (refl_preserving 0).measure_preimage (sector_meas 1 hs).nullMeasurableSet

private theorem angular_horizontal : ∀ᵐ u : E 2 ∂angular (E 2), u 0 ≠ 0 := by
  have hm : MeasurableSet {u : E 2 | u 0 = 0} :=
    measurableSet_eq_fun (EuclideanSpace.proj 0).continuous.measurable measurable_const
  have hs : volume (CapillaryLp.Steiner.sector 1 {u : E 2 | u 0 = 0}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (ae_coord (0:Fin 2)))
    intro u he hu
    have hh : ‖u‖⁻¹ * u 0 = 0 := he.2.2
    exact (mul_ne_zero (inv_ne_zero he.1.ne') hu) hh
  rw [sector_volume one_pos hm,mul_eq_zero] at hs
  simpa only [ae_iff,not_not] using hs.resolve_left (coeff_pos one_pos _).ne'

def rightArc (c : ℝ) := {u ∈ arc 1 c | 0 < u 0}

/-- The factor of two on p. 13 follows from horizontal symmetry. -/
theorem symmetry_integral (c : ℝ) {f : E 2 → ℝ} (hi : IntegrableOn f (arc 1 c) (angular (E 2)))
    (hs : ∀ u v : E 2, |u 0| = |v 0| → z u = z v → f u = f v) :
    (∫ u in arc 1 c, f u ∂angular (E 2)) = 2 * ∫ u in rightArc c, f u ∂angular (E 2) := by
  let L := flip ⁻¹' rightArc c
  have hm : MeasurableSet (rightArc c) := (arc_compact 1 c).measurableSet.inter
    (measurableSet_lt (measurable_const (a:=(0:ℝ)))
      (EuclideanSpace.proj (0:Fin 2)).continuous.measurable)
  have he (u : E 2) : u ∈ L ↔ u ∈ arc 1 c ∧ u 0 < 0 := by
    simp [L,rightArc,arc,flip_z,flip_norm,flip_left]
  have hdis : Disjoint L (rightArc c) := by
    exact disjoint_left.mpr fun _ hl hr => (he _ |>.mp hl).2.not_ge hr.2.le
  have hu : arc 1 c =ᵐ[angular (E 2)] L ∪ rightArc c := by
    filter_upwards [angular_horizontal] with u hu
    rw [mem_union,he]
    change _ ↔ _ ∨ (_ ∧ 0 < u 0)
    rcases lt_or_gt_of_ne hu with h|h <;> simp [h,not_lt.mpr h.le]
  have hf : Function.Injective flip := by
    have hh : Function.Involutive flip := by
      intro u
      ext i
      simp only [flip,refl_apply]
      split <;> simp
    exact hh.injective
  have h := (flip_preserving.restrict_preimage hm).integral_comp
    (flip.continuous.measurable.measurableEmbedding hf) f
  have heq (u : E 2) : f (flip u) = f u := hs _ _ (refl_abs _ _ _) (flip_z u)
  simp_rw [heq] at h
  rw [Measure.restrict_congr_set hu,setIntegral_union hdis hm
    (hi.mono_set (fun _ hx => ((he _).mp hx).1)) (hi.mono_set fun _ hx => hx.1),
    h,two_mul]

theorem full_arc_lower {h : E 2 → ℝ} (hc : c ∈ Ioo (-1) 0)
    (hh : Continuous h) (hp : ∀ u ∈ arc 1 c, 0 < h u) :
    (1-c^2)^3 / 2 * (∫ u in arc 1 c, 1 / h u ^ 2 ∂angular (E 2)) ≤ capIntegral c h := by
  let μ := angular (E 2)
  have hl : Continuous (ell (n:=1) c) := continuous_const.sub (continuous_const.mul (z_cont 1))
  have hi : IntegrableOn (fun u => ell c u ^ 3 / h u ^ 2) (arc 1 c) μ :=
    (((hl.pow 3).continuousOn).div (hh.pow 2).continuousOn
      (fun _ hx => pow_ne_zero _ (hp _ hx).ne')).integrableOn_compact (arc_compact 1 c)
  have hj : IntegrableOn (fun u => 1 / h u ^ 2) (arc 1 c) μ :=
    (continuousOn_const.div (hh.pow 2).continuousOn
      (fun _ hx => pow_ne_zero _ (hp _ hx).ne')).integrableOn_compact (arc_compact 1 c)
  have he : {u : E 2 | c ≤ z u} =ᵐ[μ] arc 1 c := by
    filter_upwards [angular_sphere] with u hu
    simp [arc,hu]
  rw [capIntegral,Measure.restrict_congr_set he,div_mul_eq_mul_div,← integral_const_mul]
  norm_num only [Nat.cast_one,one_add_one_eq_two]
  refine div_le_div_of_nonneg_right (setIntegral_mono_on (hj.const_mul _) hi
    (arc_compact 1 c).measurableSet ?_) (by norm_num)
  intro u hu
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by nlinarith [hc.1,hc.2]) (ell_lower hc hu) 3) (sq_nonneg _)

theorem half_arc_lower {h : E 2 → ℝ} (hc : c ∈ Ioo (-1) 0)
    (hh : Continuous h) (hp : ∀ u ∈ arc 1 c, 0 < h u)
    (he : ∀ u v : E 2, |u 0| = |v 0| → z u = z v → h u = h v) :
    (1-c^2)^3 * (∫ u in rightArc c, 1 / h u ^ 2 ∂angular (E 2)) ≤ capIntegral c h := by
  have hi : IntegrableOn (fun u => 1 / h u ^ 2) (arc 1 c) (angular (E 2)) :=
    (continuousOn_const.div (hh.pow 2).continuousOn
      (fun _ hx => pow_ne_zero _ (hp _ hx).ne')).integrableOn_compact (arc_compact 1 c)
  have hlow := full_arc_lower hc hh hp
  rw [symmetry_integral c hi (fun u v hx hz => by rw [he _ _ hx hz]),
    ← mul_assoc,div_mul_cancel₀ _ (by norm_num)] at hlow
  exact hlow

/-- Restricting the right half of the polar integral to a short arc
of width d on which the support function is at most 1/R. -/
theorem short_arc_integral {h : E 2 → ℝ} {R : ℝ} (hc : c ∈ Ioo (-1) 0)
    (hh : Continuous h) (hp : ∀ u ∈ arc 1 c, 0 < h u)
    (he : ∀ u v : E 2, |u 0| = |v 0| → z u = z v → h u = h v)
    (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hu : ∀ ψ ∈ Icc a (a+d), circle ψ ∈ arc 1 c)
    (ha : Icc a (a+d) ⊆ Ioo (-(π/2)) (π/2))
    (hs : ∀ ψ ∈ Icc a (a+d), R * h (circle ψ) ≤ 1) :
    d * ((1-c^2)^3 * R^2) ≤ capIntegral c h := by
  let μ := angular (E 2)
  let A := circle '' Icc a (a+d)
  let G (u : E 2) := 1 / h u ^ 2
  have hsub : A ⊆ rightArc c := image_subset_iff.mpr fun ψ hψ =>
    ⟨hu _ hψ,cos_pos_of_mem_Ioo (ha hψ)⟩
  have hi : IntegrableOn G (arc 1 c) μ :=
    (continuousOn_const.div (hh.pow 2).continuousOn
      (fun _ hx => pow_ne_zero _ (hp _ hx).ne')).integrableOn_compact (arc_compact 1 c)
  have hm : (∫ u in A, G u ∂μ) ≤ ∫ u in rightArc c, G u ∂μ :=
    setIntegral_mono_set (hi.mono_set (fun _ hx => hx.1))
      (Eventually.of_forall fun _ => div_nonneg zero_le_one (sq_nonneg _))
      (Eventually.of_forall fun _ h => hsub h)
  have hlow : (∫ _ in A, R^2 ∂μ) ≤ ∫ u in A, G u ∂μ := by
    refine setIntegral_mono_on (integrable_const _) (hi.mono_set fun _ hx => (hsub hx).1)
      (circular_arc_compact a d).measurableSet ?_
    rintro _ ⟨ψ,hψ,rfl⟩
    have hpos := hp _ (hu _ hψ)
    unfold G
    rw [le_div_iff₀ (sq_pos_of_pos hpos),← mul_pow]
    exact pow_le_one₀ (mul_nonneg hR hpos.le) (hs _ hψ)
  rw [setIntegral_const,smul_eq_mul] at hlow
  have ha' : μ.real A = d := angular_arc hd (ha.trans Ioo_subset_Icc_self)
  rw [ha'] at hlow
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hlow.trans hm)
    (pow_nonneg (by nlinarith [hc.1,hc.2] : 0 ≤ 1-c^2) 3)).trans (half_arc_lower hc hh hp he)

/-- Estimate (3.1) and the asymptotic on p. 14 yield a linear lower bound in b. -/
theorem integral_growth (hθ : θ ∈ Ioo (π/2) π) :
    ∀ᶠ b : ℝ in atTop, b * (sin θ ^ 4 / 4) ≤ capIntegral (cos θ) (support θ b) := by
  have hp := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1,pi_pos] : 0 < θ) hθ.2
  have ha := phi_range hθ
  have hw : Tendsto width atTop (𝓝 0) := width_zero.mono_right nhdsWithin_le_nhds
  filter_upwards [eventually_gt_atTop (1:ℝ),hw.eventually (gt_mem_nhds (neg_pos.mpr ha.2)),
    (upper_asymptotic hθ).eventually (gt_mem_nhds (show sin θ < 2 * sin θ by linarith))]
    with b hb hd hu
  have hb' : 0 < b := by linarith
  have hd' : phi θ + width b < 0 := by linarith
  let R := b^2 / (2 * sin θ)
  have hψ : ∀ ψ ∈ Icc (phi θ) (phi θ + width b), circle ψ ∈ arc 1 (cos θ) := by
    intro ψ hψ
    refine ⟨circle_norm _,?_⟩
    rw [circle_z,← sin_pi_div_two_sub θ]
    exact sin_le_sin_of_le_of_le_pi_div_two ha.1.le (by linarith [hψ.2,pi_pos]) hψ.1
  have hsub : Icc (phi θ) (phi θ + width b) ⊆ Ioo (-(π/2)) (π/2) :=
    Icc_subset_Ioo ha.1 (by linarith [pi_pos])
  have hs : ∀ ψ ∈ Icc (phi θ) (phi θ + width b), R * support θ b (circle ψ) ≤ 1 := by
    intro ψ hψ
    rw [show R = b^2 / (2 * sin θ) by rfl,div_mul_eq_mul_div,div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_left (support_upper hθ hb hd' hψ)
      (sq_nonneg b)).trans hu.le
  refine le_trans ?_ (short_arc_integral (cos_range hθ) (support_continuous θ b)
    (fun u hu => support_pos hθ hb' hu.1) (fun _ _ hx hz => support_even hx hz)
    (show 0 ≤ R by unfold R; positivity)
    (show 0 ≤ width b by unfold width; positivity) hψ hsub hs)
  rw [← eq_sub_iff_add_eq.mpr (sin_sq_add_cos_sq θ),width]
  unfold R
  field_simp
  norm_num

/-- Example 2 by the angular integral over the interval of length b⁻³. -/
theorem example_2_via_integral (hθ : θ ∈ Ioo (π/2) π) :
    Tendsto (fun b => volume.real (ellipse θ b) * volume.real (Polar.body (cos θ) (support θ b)))
      atTop atTop := by
  have hp := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1,pi_pos] : 0 < θ) hθ.2
  have hc : |cos θ| < 1 := by rw [abs_of_neg (cos_range hθ).2]; linarith [(cos_range hθ).1]
  have hdiv : Tendsto (fun b : ℝ => π/2 * (b * (sin θ ^ 4 / 4))) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (Tendsto.atTop_mul_const (by positivity) tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [eventually_gt_atTop (0:ℝ),integral_growth hθ] with b hb h
  have he := Polar.volume_body_abs hc (support_continuous θ b)
    (fun u hu _ => support_pos hθ hb hu)
  exact mul_le_mul (ellipse_area hθ hb) (h.trans_eq he.symm) (by positivity) measureReal_nonneg

end CapillaryBS.Oblique
