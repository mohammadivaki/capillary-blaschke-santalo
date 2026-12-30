import CapillaryBS.ObliqueSector
import CapillaryBS.Coordinates

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.Oblique
open CapillaryBS.Dual
set_option maxHeartbeats 1500000

variable {n : ℕ} {θ b c t ψ : ℝ}
/-- The semiaxes are 1/b and b. The center is at height ηb. -/
def stretch (b : ℝ) : E 2 →L[ℝ] E 2 := diag (pair b⁻¹ b)
def denom (θ b : ℝ) := √(b^4 + tan θ^2)
def eta (θ b : ℝ) := b^2 / denom θ b
def shift (θ b : ℝ) := b^3 / denom θ b

def ellipse (θ b : ℝ) : Set (E 2) :=
  ((shift θ b • axial 1) +ᵥ (stretch b '' closedBall 0 1)) ∩ {x | 0 ≤ z x}

def support (θ b : ℝ) (u : E 2) := shift θ b * z u + ‖stretch b u‖

theorem denom_sq (θ b : ℝ) : denom θ b ^ 2 = b^4 + tan θ^2 :=
  Real.sq_sqrt (by positivity)

theorem denom_pos (θ : ℝ) (hb : 0 < b) : 0 < denom θ b := by
  unfold denom
  positivity

theorem eta_range (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) : eta θ b ∈ Ioo 0 1 := by
  have ht : tan θ ≠ 0 := by
    rw [tan_eq_sin_div_cos]
    exact div_ne_zero (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1,pi_pos]) hθ.2).ne'
      (cos_range hθ).2.ne
  refine ⟨div_pos (by positivity) (denom_pos _ hb), (div_lt_one (denom_pos _ hb)).mpr ?_⟩
  rw [denom,Real.lt_sqrt (by positivity)]
  nlinarith [sq_pos_of_ne_zero ht]

theorem shift_eq (θ b : ℝ) : shift θ b = eta θ b * b := by unfold shift eta; ring

theorem shift_range (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) : shift θ b ∈ Ioo 0 b := by
  rw [shift_eq]
  exact ⟨mul_pos (eta_range hθ hb).1 hb, mul_lt_of_lt_one_left hb (eta_range hθ hb).2⟩

@[simp] theorem stretch_x (b : ℝ) (u : E 2) : stretch b u 0 = b⁻¹ * u 0 := rfl
@[simp] theorem stretch_y (b : ℝ) (u : E 2) : stretch b u 1 = b * u 1 := rfl
@[simp] theorem stretch_z (b : ℝ) (u : E 2) : z (stretch b u) = b * z u := rfl

theorem stretch_inv (hb : 0 < b) (u : E 2) : stretch b⁻¹ (stretch b u) = u := by
  ext i
  fin_cases i <;> simp [hb.ne']

theorem stretch_pos (hb : 0 < b) {u : E 2} (hu : ‖u‖ = 1) : 0 < ‖stretch b u‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hh := stretch_inv hb u
  rw [he,map_zero] at hh
  simp [← hh] at hu

theorem stretch_inner (b : ℝ) (u v : E 2) : ⟪stretch b u,v⟫ = ⟪u,stretch b v⟫ := by
  simp only [plane_inner,stretch_x,stretch_y]
  ring

theorem stretch_sq (b : ℝ) (u : E 2) :
    ‖stretch b u‖^2 = (b⁻¹)^2*(u 0)^2 + b^2*(z u)^2 := by
  change _ = _ + b^2*(u 1)^2
  simp only [plane_norm,stretch_x,stretch_y,mul_pow]

theorem support_continuous (θ b : ℝ) : Continuous (support θ b) :=
  (continuous_const.mul (EuclideanSpace.proj (Fin.last 1)).continuous).add
    (stretch b).continuous.norm

theorem support_pos (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) {u : E 2}
    (hu : ‖u‖ = 1) : 0 < support θ b u := by
  have he := shift_range hθ hb
  have h := z_abs (stretch b u)
  rw [stretch_z,abs_mul,abs_of_pos hb] at h
  by_cases hz : 0 ≤ z u
  · exact add_pos_of_nonneg_of_pos (mul_nonneg he.1.le hz) (stretch_pos hb hu)
  · push Not at hz
    rw [abs_of_neg hz] at h
    unfold support
    nlinarith only [h, mul_lt_mul_of_neg_right he.2 hz]

theorem support_even {u v : E 2} (hx : |u 0| = |v 0|) (hy : z u = z v) :
    support θ b u = support θ b v := by
  have he : ‖stretch b u‖ = ‖stretch b v‖ :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [stretch_sq,stretch_sq,hy,← sq_abs (u 0),hx,sq_abs])
  rw [support,support,he,hy]

theorem ellipse_compact (θ b : ℝ) : IsCompact (ellipse θ b) :=
  (((isCompact_closedBall _ _).image (stretch b).continuous).vadd _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (Fin.last 1)).continuous)

theorem ellipse_convex (θ b : ℝ) : Convex ℝ (ellipse θ b) :=
  (((convex_closedBall _ _).linear_image (stretch b).toLinearMap).vadd _).inter
    (convex_halfSpace_ge ((EuclideanSpace.proj (Fin.last 1) : E 2 →L[ℝ] ℝ).toLinearMap.isLinear) _)

theorem ellipse_area (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) :
    π/2 ≤ volume.real (ellipse θ b) := by
  let S := closedBall (0 : E 2) 1 ∩ {x | 0 ≤ z x}
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (Fin.last 1)).continuous)
  have he : closedBall 0 1 ⊆ S ∪ (-S) := by
    intro x hx
    rcases le_total 0 (z x) with h|h
    · exact Or.inl ⟨hx,h⟩
    · right
      change -x ∈ S
      exact ⟨by simpa using hx, by change 0 ≤ z (-x); rw [z_neg]; linarith⟩
  have hs' := (measureReal_mono (μ:=volume) he (hs.union hs.neg).measure_ne_top).trans
    (measureReal_union_le S (-S))
  rw [Measure.real_def,EuclideanSpace.volume_closedBall_fin_two,ENNReal.ofReal_one,one_pow,
    one_mul,ENNReal.toReal_ofReal pi_nonneg,Measure.real_def,Measure.real_def,
    Measure.measure_neg] at hs'
  have hsub : shift θ b • axial 1 +ᵥ (stretch b '' S) ⊆ ellipse θ b := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨⟨_,⟨u,hu.1,rfl⟩,rfl⟩,?_⟩
    change 0 ≤ z (shift θ b • axial 1 + stretch b u)
    rw [z_add,z_smul,axis_z,mul_one,stretch_z]
    exact add_nonneg (shift_range hθ hb).1.le (mul_nonneg hb.le hu.2)
  refine le_trans ?_ (measureReal_mono hsub (ellipse_compact _ _).measure_ne_top)
  have hd : (stretch b).det = 1 := by
    rw [stretch,diag_det,Fin.prod_univ_two,pair_x,pair_y,inv_mul_cancel₀ hb.ne']
  rw [Measure.real_def,measure_vadd]
  change _ ≤ (volume ((stretch b).toLinearMap '' S)).toReal
  rw [Measure.addHaar_image_linearMap]
  change _ ≤ (ENNReal.ofReal |(stretch b).det| * volume S).toReal
  rw [hd,abs_one,ENNReal.ofReal_one,one_mul]
  linarith

end CapillaryBS.Oblique
