import CapillaryBS.ObliqueCurve

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.Oblique
open CapillaryBS.Dual
set_option maxHeartbeats 1500000

variable {n : ℕ} {θ b c t ψ : ℝ}
def coords (θ b : ℝ) (x : E 2) := stretch b⁻¹ (x - shift θ b • axial 1)

theorem coords_surface (θ : ℝ) (hb : 0 < b) (x : E 2) :
    coords θ b (surface θ b x) = x := by rw [coords,surface,add_sub_cancel_left,stretch_inv hb]

theorem surface_coords (θ : ℝ) (hb : 0 < b) (x : E 2) :
    surface θ b (coords θ b x) = x := by
  have he := stretch_inv (inv_pos.mpr hb) (x - shift θ b • axial 1)
  rw [inv_inv] at he
  rw [surface,coords,he,add_sub_cancel]

theorem ellipse_iff (θ : ℝ) (hb : 0 < b) (x : E 2) :
    x ∈ ellipse θ b ↔ ‖coords θ b x‖ ≤ 1 ∧ 0 ≤ z x := by
  constructor
  · rintro ⟨⟨_,⟨u,hu,rfl⟩,rfl⟩,hz⟩
    refine ⟨?_,hz⟩
    change ‖coords θ b (surface θ b u)‖ ≤ 1
    rw [coords_surface θ hb]
    simpa using hu
  · rintro ⟨hu,hz⟩
    exact ⟨⟨_,⟨coords θ b x,by simpa using hu,rfl⟩,surface_coords θ hb x⟩,hz⟩

theorem ellipse_equation (θ : ℝ) (hb : 0 < b) (x : E 2) :
    x ∈ ellipse θ b ↔ (x 0)^2 / (b⁻¹)^2 + (x 1 - shift θ b)^2 / b^2 ≤ 1 ∧ 0 ≤ x 1 := by
  rw [ellipse_iff θ hb]
  apply and_congr_left'
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,one_pow]
  have ha : axial 1 0 = 0 := by simp [axial,EuclideanSpace.single]
  rw [coords,stretch_sq,z_sub,z_smul,axis_z,mul_one,PiLp.sub_apply,
    PiLp.smul_apply,ha,smul_zero,sub_zero,inv_inv]
  change b ^ 2 * x 0 ^ 2 + (b⁻¹)^2 * (x 1 - shift θ b)^2 ≤ _ ↔ _
  simp [div_eq_mul_inv,inv_pow,mul_comm]

theorem ellipse_interior (θ : ℝ) (hb : 0 < b) {x : E 2}
    (hu : ‖coords θ b x‖ < 1) (hz : 0 < z x) : x ∈ interior (ellipse θ b) := by
  have hc : Continuous (coords θ b) := (stretch b⁻¹).continuous.comp
    (continuous_id.sub continuous_const)
  have he : Continuous (z : E 2 → ℝ) := (EuclideanSpace.proj (Fin.last 1)).continuous
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hc.norm.continuousAt.eventually (gt_mem_nhds hu),
    he.continuousAt.eventually (lt_mem_nhds hz)] with y hy hy'
  exact (ellipse_iff θ hb _).mpr ⟨hy.le,hy'.le⟩

theorem ellipse_nonempty_interior (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) :
    (interior (ellipse θ b)).Nonempty := by
  refine ⟨surface θ b 0,ellipse_interior θ hb ?_ ?_⟩
  · rw [coords_surface θ hb,norm_zero]
    norm_num
  · rw [z_surface,z_zero,mul_zero,add_zero]
    exact (shift_range hθ hb).1

theorem curve_locus (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) :
    X θ b '' domain θ b = {x | ‖coords θ b x‖ = 1 ∧ 0 ≤ z x} := by
  have he : circle '' domain θ b = arc 1 (-eta θ b) := circle_arc (eta_range hθ hb)
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨?_,?_⟩
    · rw [X,coords_surface θ hb,circle_norm]
    · have hp : circle t ∈ arc 1 (-eta θ b) := he ▸ mem_image_of_mem circle ht
      exact (surface_top θ hb _).mpr hp.2
  rintro ⟨hx,hz⟩
  have hm : coords θ b x ∈ arc 1 (-eta θ b) :=
    ⟨hx,(surface_top θ hb _).mp (by rw [surface_coords θ hb]; exact hz)⟩
  rw [← he] at hm
  obtain ⟨t,ht,he'⟩ := hm
  exact ⟨t,ht,by rw [X,he',surface_coords θ hb]⟩

theorem curve_boundary (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) :
    X θ b '' domain θ b ⊆ frontier (ellipse θ b) := by
  rintro x hx
  have hm := hx
  rw [curve_locus hθ hb] at hm
  refine ⟨subset_closure ((ellipse_iff θ hb _).mpr ⟨hm.1.le,hm.2⟩),?_⟩
  rintro hi
  obtain ⟨t,_,rfl⟩ := hx
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hy : X θ b t + (ε/2) • N b t ∈ ball (X θ b t) ε := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),N_norm hb,mul_one]
    linarith
  have h := normal_outward θ hb t _ (he hy)
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,N_norm hb,one_pow,mul_one] at h
  linarith

theorem boundary_curve (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) :
    frontier (ellipse θ b) ∩ {x | 0 < z x} ⊆ X θ b '' domain θ b := by
  rw [curve_locus hθ hb]
  rintro x ⟨hx,hz⟩
  have hm := (ellipse_compact θ b).isClosed.closure_subset hx.1
  have hu := (ellipse_iff θ hb x).mp hm
  exact ⟨hu.1.eq_or_lt.resolve_right (fun hs => hx.2 (ellipse_interior θ hb hs hz)),hu.2⟩

end CapillaryBS.Oblique
