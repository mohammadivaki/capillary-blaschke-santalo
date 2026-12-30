import CapillaryBS.ObliqueNormal

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.Oblique
open CapillaryBS.Dual
set_option maxHeartbeats 1500000

variable {n : ℕ} {θ b c t ψ : ℝ}
def velocity (t : ℝ) := pair (-sin t) (cos t)

theorem circle_deriv (t : ℝ) : HasDerivAt circle (velocity t) t := by
  have he : HasDerivAt (fun t => ![cos t,sin t]) ![-sin t,cos t] t := by
    refine hasDerivAt_pi.mpr ?_
    intro i
    fin_cases i
    · exact hasDerivAt_cos t
    · exact hasDerivAt_sin t
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t he

theorem velocity_deriv (t : ℝ) : HasDerivAt velocity (-circle t) t := by
  have he : HasDerivAt (fun t => ![-sin t,cos t]) (-![cos t,sin t]) t := by
    refine hasDerivAt_pi.mpr ?_
    intro i
    fin_cases i
    · exact (hasDerivAt_sin t).neg
    · exact hasDerivAt_cos t
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t he

theorem smooth (θ b : ℝ) : ContDiff ℝ ∞ (X θ b) := by
  have hc : ContDiff ℝ ∞ circle := by
    refine contDiff_euclidean.mpr ?_
    intro i
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  exact contDiff_const.add ((stretch b).contDiff.comp hc)

theorem first (θ b t : ℝ) : deriv (X θ b) t = stretch b (velocity t) :=
  (((stretch b).hasFDerivAt.comp_hasDerivAt t (circle_deriv t)).const_add
    (shift θ b • axial 1)).deriv

theorem second (θ b t : ℝ) : deriv (deriv (X θ b)) t = -stretch b (circle t) := by
  rw [funext (first θ b), ← map_neg]
  exact ((stretch b).hasFDerivAt.comp_hasDerivAt t (velocity_deriv t)).deriv

theorem regular (θ : ℝ) (hb : 0 < b) (t : ℝ) : 0 < ‖deriv (X θ b) t‖ := by
  rw [first]
  apply stretch_pos hb
  have he : ‖velocity t‖^2 = 1 := by simp [plane_norm,velocity]
  nlinarith [norm_nonneg (velocity t)]

theorem normal_stretch (hb : 0 < b) (t : ℝ) :
    stretch b (N b t) = ‖stretch b⁻¹ (circle t)‖⁻¹ • circle t := by
  have he := stretch_inv (inv_pos.mpr hb) (circle t)
  rw [inv_inv] at he
  rw [N,basePoint,map_smul,he]

theorem normal_orthogonal (θ : ℝ) (hb : 0 < b) (t : ℝ) :
    ⟪deriv (X θ b) t,N b t⟫ = 0 := by
  rw [first,stretch_inner,normal_stretch hb,real_inner_smul_right]
  have he : ⟪velocity t,circle t⟫ = 0 := by
    simp only [plane_inner,velocity,circle,pair_x,pair_y]
    ring
  rw [he,mul_zero]

theorem normal_outward (θ : ℝ) (hb : 0 < b) (t : ℝ) :
    ∀ x ∈ ellipse θ b, ⟪x,N b t⟫ ≤ ⟪X θ b t,N b t⟫ := by
  rintro _ ⟨⟨_,⟨v,hv,rfl⟩,rfl⟩,_⟩
  rw [← X_eq θ hb,tangent_eq θ hb (N_norm hb _)]
  exact surface_upper _ _ _ _ (by simpa using hv)

/-- The second fundamental form is positive on the tangent vector X'(t). -/
theorem strict_convexity (θ : ℝ) (hb : 0 < b) (t : ℝ) :
    0 < -⟪deriv (deriv (X θ b)) t,N b t⟫ := by
  rw [second,inner_neg_left,neg_neg,stretch_inner,normal_stretch hb,real_inner_smul_right,
    real_inner_self_eq_norm_sq,circle_norm,one_pow,mul_one]
  exact inv_pos.mpr (stretch_pos (inv_pos.mpr hb) (circle_norm _))

theorem contact_angle (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) (t : ℝ) :
    z (X θ b t) = 0 ↔ ⟪N b t,axial 1⟫ = cos θ := by
  rw [inner_ax,← X_eq θ hb]
  exact (tangent_contact hθ hb (N_norm hb t)).2

end CapillaryBS.Oblique
