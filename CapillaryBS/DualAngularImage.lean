import CapillaryBS.DualAngles

/-! # The angular construction of the inverse on p. 7 -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

namespace Angles

variable {φ r : ℝ}

/-- The two coordinate formulas at the top of p. 7. -/
theorem components (hc : 0 < c) (h1 : c < 1) (hr : 0 < r)
    (hφ : φ ∈ Ioo 0 (π/2)) (he : root c x = r) (hz : z x = r*cos φ) :
    z (DV c x) = r*(1+c*cos φ)*(c+cos φ) / (s c)^4 ∧
    hor (DV c x) = ((1+c*cos φ)/(s c)^2) • hor x := by
  have hp := quadrant_cos hφ
  have hs := s_pos hc h1
  have hx : 0 < z x := hz.symm ▸ mul_pos hr hp
  have hg : gaugeC c x = r*(1+c*cos φ)/(s c)^2 := by
    rw [eq_div_iff (by positivity),s_sq hc h1,mul_comm,gauge_relation hc h1 hx,he,hz]
    ring
  constructor
  · rw [z_DV,he,hz,hg]
    field_simp
    linear_combination cos φ * (s_sq hc h1)
  · rw [hor,z_DV,DV,hg,he,hor]
    rw [show r*(1+c*cos φ)/(s c)^2/r = (1+c*cos φ)/(s c)^2 by field_simp]
    module

theorem image_slope (hc : 0 < c) (h1 : c < 1) (hn : 0 < n) (hx : x ∈ pos (n+1)) :
    ‖hor (DV c x)‖ / z (DV c x) = slope c (angle c x) := by
  obtain ⟨hφ,hz,hh⟩ := angle_data hc h1 hn hx
  have hr := root_pos hc h1 (norm_pos_z (show 0 < z x from hx _))
  have hs := s_pos hc h1
  have hp := quadrant_cos hφ
  obtain ⟨hxz,hxh⟩ := components hc h1 hr hφ rfl hz
  rw [hxh,hxz,norm_smul,Real.norm_of_nonneg (by positivity),hh,slope]
  field_simp

theorem image_upper (hc : 0 < c) (h1 : c < 1) (hn : 0 < n) (hx : x ∈ pos (n+1)) :
    c*‖DV c x‖ < z (DV c x) := by
  have hz : 0 < z (DV c x) := by
    have hu : 0 < z x := hx _
    have hr := root_pos hc h1 (norm_pos_z hu)
    have hg := gauge_pos hc h1 (norm_pos_z hu)
    rw [z_DV]
    positivity
  rw [← slope_criterion hc h1 hz,image_slope hc h1 hn hx]
  have hi : slope c (angle c x) ∈ slope c '' Ioo 0 (π/2) :=
    ⟨_,(angle_data hc h1 hn hx).1,rfl⟩
  rw [slope_range hc h1] at hi
  exact hi.2

def radius (c φ : ℝ) (y : E (n+1)) :=
  (s c)^4*z y / ((1+c*cos φ)*(c+cos φ))

def preimage (c φ r : ℝ) (y : E (n+1)) :=
  r • ((sin φ / s c / ‖hor y‖) • hor y + cos φ • axial n)

theorem preimage_pos (hc : 0 < c) (h1 : c < 1) (hn : 0 < n)
    (hy : y ∈ pos (n+1)) (hφ : φ ∈ Ioo 0 (π/2)) (hr : 0 < r) :
    preimage c φ r y ∈ pos (n+1) := by
  have hp := quadrant_cos hφ
  have hq := quadrant_sin hφ
  have hs := s_pos hc h1
  have hh := hor_pos hn hy
  intro i
  by_cases hi : i = Fin.last n
  · subst i
    change 0 < z (preimage c φ r y)
    rw [preimage,z_smul,z_add,z_smul,z_hor,mul_zero,zero_add,z_smul,axis_z]
    positivity
  have he : axial n i = 0 := by simp [axial,EuclideanSpace.single,hi]
  change 0 < r*((sin φ / s c / ‖hor y‖) * (y i - z y * axial n i) + cos φ * axial n i)
  rw [he,mul_zero,sub_zero,mul_zero,add_zero]
  exact mul_pos hr (mul_pos (by positivity) (hy i))

theorem preimage_data (hc : 0 < c) (h1 : c < 1) (hn : 0 < n)
    (hy : y ∈ pos (n+1)) (hφ : φ ∈ Ioo 0 (π/2)) (hr : 0 < r) :
    root c (preimage c φ r y) = r ∧ z (preimage c φ r y) = r*cos φ ∧
      hor (preimage c φ r y) = (r*(sin φ / s c / ‖hor y‖)) • hor y := by
  have hz : z (preimage c φ r y) = r*cos φ := by
    rw [preimage,z_smul,z_add,z_smul,z_hor,mul_zero,zero_add,z_smul,axis_z,mul_one]
  have hh : hor (preimage c φ r y) = (r*(sin φ / s c / ‖hor y‖)) • hor y := by
    rw [hor,hz,preimage,smul_add,smul_smul,smul_smul,add_sub_cancel_right]
  refine ⟨?_,hz,hh⟩
  have hs := s_pos hc h1
  have hu := hor_pos hn hy
  have ht := quadrant_sin hφ
  apply (sq_eq_sq₀ (show 0 ≤ root c (preimage c φ r y) from Real.sqrt_nonneg _) hr.le).mp
  rw [root_angle hc h1,hz,hh,norm_smul,Real.norm_of_nonneg (by positivity)]
  have he : s c * (r*(sin φ / s c / ‖hor y‖)*‖hor y‖) = r*sin φ := by field_simp
  rw [he]
  linear_combination r^2 * sin_sq_add_cos_sq φ

theorem inverse (hc : 0 < c) (h1 : c < 1) (hn : 0 < n)
    (hy : y ∈ pos (n+1)) (hφ : φ ∈ Ioo 0 (π/2))
    (hf : slope c φ = ‖hor y‖ / z y) :
    preimage c φ (radius c φ y) y ∈ pos (n+1) ∧ DV c (preimage c φ (radius c φ y) y) = y := by
  have hz : 0 < z y := hy _
  have hs := s_pos hc h1
  have hp := quadrant_cos hφ
  have hu := hor_pos hn hy
  have hr : 0 < radius c φ y := by unfold radius; positivity
  refine ⟨preimage_pos hc h1 hn hy hφ hr,?_⟩
  obtain ⟨he,hz',hh⟩ := preimage_data hc h1 hn hy hφ hr
  obtain ⟨hxz,hxh⟩ := components hc h1 hr hφ he hz'
  have hez : z (DV c (preimage c φ (radius c φ y) y)) = z y := by
    rw [hxz,radius]
    field_simp
  have heh : hor (DV c (preimage c φ (radius c φ y) y)) = hor y := by
    rw [hxh,hh,smul_smul,radius]
    have ht : (1+c*cos φ)/s c^2 *
        (s c^4*z y / ((1+c*cos φ)*(c+cos φ)) * (sin φ/s c/‖hor y‖)) = 1 := by
      unfold slope at hf
      rw [div_eq_div_iff (by positivity) hz.ne'] at hf
      field_simp
      linarith only [hf]
    rw [ht,one_smul]
  rw [hor,hor,hez] at heh
  simpa using heh

theorem onto (hc : 0 < c) (h1 : c < 1) (hn : 0 < n) :
    SurjOn (DV c) (pos (n+1)) (sector c) := by
  intro y hy
  have hz : 0 < z y := hy.1 _
  have hi : ‖hor y‖ / z y ∈ slope c '' Ioo 0 (π/2) := by
    rw [slope_range hc h1]
    exact ⟨div_pos (hor_pos hn hy.1) hz,(slope_criterion hc h1 hz).mpr hy.2⟩
  obtain ⟨φ,hφ,hf⟩ := hi
  exact ⟨_,inverse hc h1 hn hy.1 hφ hf⟩

end Angles
end CapillaryBS.Dual
