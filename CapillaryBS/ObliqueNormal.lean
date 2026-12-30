import CapillaryBS.ObliqueContact

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.Oblique
open CapillaryBS.Dual
set_option maxHeartbeats 1500000

variable {n : ℕ} {θ b c t ψ : ℝ}
/-- The ellipse X(t) and its outer unit normal N(t) on pp. 12–13. -/
def X (θ b t : ℝ) := surface θ b (circle t)
def N (b t : ℝ) := basePoint b⁻¹ (circle t)

def domain (θ b : ℝ) := Icc (-arcsin (eta θ b)) (π + arcsin (eta θ b))

theorem X_formula (θ b t : ℝ) : X θ b t = pair (b⁻¹*cos t) (b*sin t + shift θ b) := by
  have ha : axial 1 0 = 0 := by simp [axial,EuclideanSpace.single]
  ext i
  fin_cases i
  · simp [X,surface,ha,circle]
  · change z (surface _ _ _) = _
    rw [z_surface,circle_z,add_comm (shift θ b)]
    rfl

theorem N_formula (b t : ℝ) :
    N b t = (√(b^2 * cos t^2 + (b⁻¹)^2 * sin t^2))⁻¹ • pair (b*cos t) (b⁻¹*sin t) := by
  have he : stretch b⁻¹ (circle t) = pair (b*cos t) (b⁻¹*sin t) := by
    ext i
    fin_cases i <;> simp [circle]
  have hs : ‖stretch b⁻¹ (circle t)‖ = √(b^2 * cos t^2 + (b⁻¹)^2 * sin t^2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _),stretch_sq,inv_inv,circle_z]
    rfl
  rw [N,basePoint,hs,he]

theorem N_norm (hb : 0 < b) (t : ℝ) : ‖N b t‖ = 1 :=
  base_unit (inv_pos.mpr hb) (circle_norm _)

theorem base_inv (hb : 0 < b) {u : E 2} (hu : ‖u‖ = 1) :
    basePoint b⁻¹ (basePoint b u) = u := by
  have hp := stretch_pos hb hu
  rw [basePoint,basePoint,map_smul,stretch_inv hb,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),hu,mul_one,inv_inv,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

theorem X_eq (θ : ℝ) (hb : 0 < b) (t : ℝ) : tangent θ b (N b t) = X θ b t := by
  have he := base_inv (inv_pos.mpr hb) (circle_norm t)
  rw [inv_inv] at he
  rw [tangent,N,he,X]

theorem circle_lift {u : E 2} (hu : ‖u‖ = 1) (hx : 0 ≤ u 0) :
    circle (arcsin (z u)) = u := by
  have he : u 0 ^ 2 = 1 - z u ^ 2 := by
    change u 0^2 = 1 - u 1^2
    rw [eq_sub_iff_add_eq,← plane_norm,hu,one_pow]
  have hz := z_abs u
  rw [hu] at hz
  ext i
  fin_cases i
  · change cos (arcsin (z u)) = u 0
    rw [cos_arcsin,← he,Real.sqrt_sq hx]
  · exact sin_arcsin (abs_le.mp hz).1 (abs_le.mp hz).2

theorem circle_arc {a : ℝ} (ha : a ∈ Ioo 0 1) :
    circle '' Icc (-arcsin a) (π + arcsin a) = arc 1 (-a) := by
  have h1 := (arcsin_lt_pi_div_two.mpr ha.2).le
  have h2 := (arcsin_nonneg.mpr ha.1.le)
  have he : sin (-arcsin a) = -a := by rw [sin_neg,sin_arcsin (by linarith [ha.1]) ha.2.le]
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨circle_norm _,?_⟩
    rw [circle_z,← he]
    rcases le_total t (π/2) with hl|hl
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hl ht.1
    rw [← sin_pi_sub t]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (by linarith) (by linarith [ht.2])
  intro hu
  have hl := arcsin_le_arcsin hu.2
  rw [arcsin_neg] at hl
  have hr := arcsin_le_pi_div_two (z u)
  rcases le_total 0 (u 0) with hx|hx
  · exact ⟨arcsin (z u),⟨hl,by linarith [pi_pos]⟩,circle_lift hu.1 hx⟩
  · let v := pair (-(u 0)) (z u)
    have hv : ‖v‖ = 1 := by
      have he : ‖v‖^2 = ‖u‖^2 := by rw [plane_norm,plane_norm,pair_x,pair_y,neg_sq]; rfl
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he).trans hu.1
    have hh := circle_lift hv (neg_nonneg.mpr hx)
    refine ⟨π - arcsin (z u),⟨by linarith [pi_pos],by linarith⟩,?_⟩
    have hx' : cos (arcsin (z u)) = -u 0 := congrArg (fun x : E 2 => x 0) hh
    have hy' : sin (arcsin (z u)) = u 1 := congrArg z hh
    ext i
    fin_cases i <;> simp [circle,cos_pi_sub,sin_pi_sub,hx',hy']

theorem surface_top (θ : ℝ) (hb : 0 < b) (u : E 2) :
    0 ≤ z (surface θ b u) ↔ -eta θ b ≤ z u := by
  rw [z_surface,shift_eq]
  constructor <;> intro h
  · apply le_of_mul_le_mul_left _ hb
    linarith
  · linarith only [mul_le_mul_of_nonneg_left h hb.le]

theorem normal_range (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) :
    N b '' domain θ b = arc 1 (cos θ) := by
  have he : circle '' domain θ b = arc 1 (-eta θ b) := circle_arc (eta_range hθ hb)
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨N_norm hb _, (tangent_contact hθ hb (N_norm hb _)).1.mp ?_⟩
    rw [X_eq _ hb,X,surface_top _ hb]
    have hm : circle t ∈ arc 1 (-eta θ b) := he ▸ mem_image_of_mem circle ht
    exact hm.2
  intro hu
  have hn := (tangent_contact hθ hb hu.1).1.mpr hu.2
  rw [tangent,surface_top θ hb] at hn
  have hx : basePoint b u ∈ arc 1 (-eta θ b) := ⟨base_unit hb hu.1,hn⟩
  rw [← he] at hx
  obtain ⟨t,ht,he'⟩ := hx
  exact ⟨t,ht,by rw [N,he',base_inv hb hu.1]⟩

end CapillaryBS.Oblique
