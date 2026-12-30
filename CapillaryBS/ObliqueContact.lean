import CapillaryBS.ObliqueEllipse

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.Oblique
open CapillaryBS.Dual
set_option maxHeartbeats 1500000

variable {n : ℕ} {θ b c t ψ : ℝ}
variable {u v : E 2}

def basePoint (b : ℝ) (u : E 2) := ‖stretch b u‖⁻¹ • stretch b u

def surface (θ b : ℝ) (x : E 2) := shift θ b • axial 1 + stretch b x

def tangent (θ b : ℝ) (u : E 2) := surface θ b (basePoint b u)

theorem base_unit (hb : 0 < b) (hu : ‖u‖ = 1) : ‖basePoint b u‖ = 1 := by
  have hp := stretch_pos hb hu
  rw [basePoint,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']

theorem z_surface (θ b : ℝ) (x : E 2) : z (surface θ b x) = shift θ b + b*z x := by
  rw [surface,z_add,z_smul,axis_z,mul_one,stretch_z]

theorem z_tangent (θ b : ℝ) (u : E 2) :
    z (tangent θ b u) = shift θ b + b^2 * (z u / ‖stretch b u‖) := by
  rw [tangent,z_surface,basePoint,z_smul,stretch_z]
  ring

theorem norm_at_rim (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b)
    (hu : ‖u‖ = 1) (hz : z u = cos θ) :
    ‖stretch b u‖ = (-cos θ) / b * denom θ b := by
  have hc := (cos_range hθ).2
  have hd := denom_pos θ hb
  have hxy : u 0 ^ 2 + cos θ ^ 2 = 1 := by
    rw [← hz]
    change u 0 ^ 2 + u 1 ^ 2 = _
    rw [← plane_norm,hu,one_pow]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg (neg_nonneg.mpr hc.le) hb.le) hd.le)).mp
  rw [stretch_sq,hz,mul_pow,denom_sq,tan_eq_sin_div_cos]
  field_simp [hc.ne]
  nlinarith only [hxy,sin_sq_add_cos_sq θ]

theorem tangent_at_rim (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b)
    (hu : ‖u‖ = 1) (hz : z u = cos θ) : z (tangent θ b u) = 0 := by
  have hc := (cos_range hθ).2
  have hd := denom_pos θ hb
  rw [z_tangent,norm_at_rim hθ hb hu hz,hz,shift]
  field_simp [hc.ne]
  ring

theorem stretch_cross (b : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (z u * ‖stretch b v‖)^2 - (z v * ‖stretch b u‖)^2 =
      (b⁻¹)^2 * (z u ^ 2 - z v ^ 2) := by
  have he (x : E 2) (hx : ‖x‖ = 1) : x 0^2 = 1 - z x^2 := by
    change x 0^2 = 1 - x 1^2
    rw [eq_sub_iff_add_eq,← plane_norm,hx,one_pow]
  rw [mul_pow,mul_pow,stretch_sq,stretch_sq,he _ hv,he _ hu]
  ring

theorem tangent_mono (θ : ℝ) (hb : 0 < b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hlt : z u < z v) (hn : z u < 0) : z (tangent θ b u) < z (tangent θ b v) := by
  have hp := stretch_pos hb hu
  have hq := stretch_pos hb hv
  rw [z_tangent,z_tangent,add_lt_add_iff_left,mul_lt_mul_iff_right₀ (sq_pos_of_pos hb),
    div_lt_div_iff₀ hp hq]
  have hu' := mul_neg_of_neg_of_pos hn hq
  rcases le_or_gt 0 (z v) with hh|hh
  · exact hu'.trans_le (mul_nonneg hh hp.le)
  have he := stretch_cross b hu hv
  have hz : 0 < z u ^ 2 - z v ^ 2 := by nlinarith
  have hpos := mul_pos (sq_pos_of_pos (inv_pos.mpr hb)) hz
  rw [← he] at hpos
  nlinarith [mul_neg_of_neg_of_pos hh hp]

theorem tangent_contact (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) (hu : ‖u‖ = 1) :
    (0 ≤ z (tangent θ b u) ↔ cos θ ≤ z u) ∧ (z (tangent θ b u) = 0 ↔ z u = cos θ) := by
  let v := circle (π/2-θ)
  have hv : ‖v‖ = 1 := circle_norm _
  have hz : z v = cos θ := sin_pi_div_two_sub θ
  have he := tangent_at_rim hθ hb hv hz
  have hc := (cos_range hθ).2
  rcases lt_trichotomy (z u) (cos θ) with hl|hl|hl
  · have hs := tangent_mono θ hb hu hv (hl.trans_eq hz.symm) (hl.trans hc)
    rw [he] at hs
    simp [hs.ne,hs.not_ge,hl.ne,hl.not_ge]
  · simp [tangent_at_rim hθ hb hu hl,hl]
  · have hs := tangent_mono θ hb hv hu (hz.trans_lt hl) (hz.trans_lt hc)
    rw [he] at hs
    simp [hl.le,hl.ne',hs.le,hs.ne']

theorem surface_upper (θ b : ℝ) (u v : E 2) (hv : ‖v‖ ≤ 1) :
    ⟪surface θ b v,u⟫ ≤ support θ b u := by
  rw [surface,inner_add_left,real_inner_smul_left,ax_inner,stretch_inner,support]
  exact add_le_add le_rfl ((real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hv))

theorem tangent_eq (θ : ℝ) (hb : 0 < b) (hu : ‖u‖ = 1) :
    ⟪tangent θ b u,u⟫ = support θ b u := by
  have hp := stretch_pos hb hu
  rw [tangent,surface,inner_add_left,real_inner_smul_left,ax_inner,stretch_inner,
    basePoint,real_inner_smul_left,real_inner_self_eq_norm_sq,support]
  field_simp

theorem ellipse_support (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) :
    Supports (cos θ) (ellipse θ b) (support θ b) := by
  intro u hu
  refine ⟨⟨tangent θ b u, ⟨?_,(tangent_contact hθ hb hu.1).1.mpr hu.2⟩,
    tangent_eq _ hb hu.1⟩, ?_⟩
  · refine ⟨_,⟨basePoint b u,?_,rfl⟩,rfl⟩
    simp [base_unit hb hu.1]
  · rintro _ ⟨_,⟨⟨_,⟨v,hv,rfl⟩,rfl⟩,_⟩,rfl⟩
    exact surface_upper _ _ _ _ (by simpa using hv)

end CapillaryBS.Oblique
