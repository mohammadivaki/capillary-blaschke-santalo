import CapillaryBS.ObliqueBase

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.Oblique
open CapillaryBS.Dual
set_option maxHeartbeats 1500000

variable {n : ℕ} {θ b c t ψ : ℝ}
def pair (x y : ℝ) : E 2 := WithLp.toLp 2 ![x,y]
@[simp] theorem pair_x (x y : ℝ) : pair x y 0 = x := rfl
@[simp] theorem pair_y (x y : ℝ) : pair x y 1 = y := rfl
@[simp] theorem pair_z (x y : ℝ) : z (pair x y) = y := rfl

theorem plane_norm (p : E 2) : ‖p‖^2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

theorem plane_inner (p q : E 2) : ⟪p,q⟫ = p 0*q 0 + p 1*q 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

def circle (ψ : ℝ) := pair (cos ψ) (sin ψ)
@[simp] theorem circle_z (ψ : ℝ) : z (circle ψ) = sin ψ := rfl
@[simp] theorem circle_norm (ψ : ℝ) : ‖circle ψ‖ = 1 := by
  have he : ‖circle ψ‖^2 = 1 := by simp [circle,plane_norm]
  nlinarith [norm_nonneg (circle ψ)]

def plane : E 2 ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem plane_volume : MeasurePreserving plane :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)

/-- Polar coordinates based on the translated circle. -/
def sectorMap (c : ℝ) (p : ℝ × ℝ) := (p.1 * cos p.2, p.1 * (sin p.2 - c))

theorem plane_ray (c : ℝ) (p : ℝ × ℝ) : plane (ray c (circle p.2) p.1) = sectorMap c p := by
  change (ray c (circle p.2) p.1 0, z (ray c (circle p.2) p.1)) = _
  rw [ray,z_smul,z_sub,z_smul,axis_z,circle_z,mul_one]
  have ha : axial 1 0 = 0 := by simp [axial,EuclideanSpace.single]
  simp [sectorMap,ha,circle]

def sectorJac (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![cos p.2, -p.1 * sin p.2; sin p.2 - c, p.1 * cos p.2]).toContinuousLinearMap

theorem sector_deriv (c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (sectorMap c) (sectorJac c p) p := by
  unfold sectorJac
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert!
    HasFDerivAt.prodMk (𝕜 := ℝ)
      (hasFDerivAt_fst.mul ((hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd))
      (hasFDerivAt_fst.mul (((hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd).sub_const c)) using
    2 <;> simp [smul_smul,add_comm,neg_mul,smul_neg,neg_smul _ (ContinuousLinearMap.snd ℝ ℝ ℝ)]

theorem sector_det (c : ℝ) (p : ℝ × ℝ) :
    (sectorJac c p).det = p.1 * (1 - c*sin p.2) := by
  simp only [sectorJac,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  linear_combination p.1 * cos_sq_add_sin_sq p.2

variable {a d R : ℝ}

theorem sector_inj (hc : c ∈ Ioo (-1) 0)
    (hu : ∀ ψ ∈ Icc a (a+d), circle ψ ∈ arc 1 c)
    (ha : Icc a (a+d) ⊆ Icc (-(π/2)) (π/2)) :
    InjOn (sectorMap c) (Ioc 0 R ×ˢ Icc a (a+d)) := by
  intro p hp q hq he
  rw [← plane_ray,← plane_ray] at he
  obtain ⟨hr,ht⟩ := ray_eq hc (hu _ hp.2) (hu _ hq.2) hp.1.1 hq.1.1 (plane.injective he)
  exact Prod.ext hr (strictMonoOn_sin.injOn (ha hp.2) (ha hq.2) (congrArg z ht))

theorem sector_area (hc : c ∈ Ioo (-1) 0) (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hu : ∀ ψ ∈ Icc a (a+d), circle ψ ∈ arc 1 c)
    (ha : Icc a (a+d) ⊆ Icc (-(π/2)) (π/2)) :
    R^2 / 2 * (d * (1 - c^2)) ≤
      volume.real (sectorMap c '' (Ioc 0 R ×ˢ Icc a (a+d))) := by
  have hj := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Ioc.prod measurableSet_Icc) (fun p _ => (sector_deriv c p).hasFDerivWithinAt)
    (sector_inj (R:=R) hc hu ha) (fun _ => (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one,sector_det] at hj
  rw [hj]
  have he : (∫ p in Ioc 0 R ×ˢ Icc a (a+d), |p.1 * (1-c*sin p.2)|) =
      (R^2 / 2) * ∫ ψ in Icc a (a+d), (1-c*sin ψ) := by
    refine Eq.trans ?_ ((setIntegral_prod_mul (μ:=volume) (ν:=volume) (fun r : ℝ => r)
      (fun ψ => 1-c*sin ψ) (Ioc 0 R) (Icc a (a+d))).trans ?_)
    · refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Icc) fun p hp => ?_
      exact abs_of_pos (mul_pos hp.1.1 (ell_pos hc (hu _ hp.2)))
    · rw [← intervalIntegral.integral_of_le hR,integral_id]
      ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hlo := setIntegral_mono_on (μ:=volume) (s:=Icc a (a+d))
    (continuous_const (y:=1-c^2)).integrableOn_Icc
    (show Continuous (fun ψ => 1-c*sin ψ) by fun_prop).integrableOn_Icc measurableSet_Icc
    (fun ψ hψ => ell_lower hc (hu _ hψ))
  simpa only [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,add_sub_cancel_left,
    max_eq_left hd] using hlo

theorem polar_area_lower {h : E 2 → ℝ} (hc : c ∈ Ioo (-1) 0)
    (hh : Continuous h) (hp : ∀ u ∈ arc 1 c, 0 < h u)
    (hR : 0 ≤ R) (hd : 0 ≤ d) (hu : ∀ ψ ∈ Icc a (a+d), circle ψ ∈ arc 1 c)
    (ha : Icc a (a+d) ⊆ Icc (-(π/2)) (π/2))
    (hs : ∀ ψ ∈ Icc a (a+d), R * h (circle ψ) ≤ 1 - c^2) :
    R^2 / 2 * (d * (1 - c^2)) ≤ volume.real (polar c h) := by
  have hm := (measurableSet_Ioc.prod measurableSet_Icc).image_of_continuousOn_injOn
    (fun p _ => (sector_deriv c p).continuousAt.continuousWithinAt) (sector_inj (R:=R) hc hu ha)
  refine (sector_area hc hR hd hu ha).trans ?_
  rw [Measure.real_def,← plane_volume.measure_preimage hm.nullMeasurableSet]
  apply measureReal_mono _ (polar_compact hh hp).measure_ne_top
  rintro x ⟨p,hp',he⟩
  have ex := plane.injective ((plane_ray c p).trans he)
  rw [← ex]
  have hpu := hu _ hp'.2
  exact ray_mem hc hpu (hp _ hpu) hp'.1.1.le
    ((mul_le_mul_of_nonneg_right hp'.1.2 (hp _ hpu).le).trans
      ((hs _ hp'.2).trans (ell_lower hc hpu)))

end CapillaryBS.Oblique
