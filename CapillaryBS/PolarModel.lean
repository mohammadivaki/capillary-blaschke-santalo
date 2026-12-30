import CapillaryBS.PolarBody

/-! # The translated spherical cap is its own capillary polar. -/

noncomputable section
open Real Set MeasureTheory Filter Topology CapillaryLp.Steiner CapillaryBS.Dual
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS.Polar
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

theorem gauge_axial (hc : 0 < c) (h1 : c < 1) (hx : 0 ≤ z x) :
    ‖x + (c * gaugeC c x) • axial n‖ = gaugeC c x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (gauge_nonneg hc h1 x)).mp
  have he := gauge_quadratic hc h1 x
  rw [abs_of_nonneg hx] at he
  rw [norm_add_sq_real,real_inner_smul_right,inner_ax,norm_ax_sq]
  linarith only [he]

theorem gauge_unitCap (hc : 0 < c) (h1 : c < 1) (hx : x ∈ unitCap c) : gaugeC c x ≤ 1 := by
  by_contra! h
  have he : x + (c * gaugeC c x) • axial n =
      x + c • axial n + (c * (gaugeC c x - 1)) • axial n := by module
  have hh := norm_add_le (x + c • axial n) ((c * (gaugeC c x - 1)) • axial n)
  rw [← he,gauge_axial hc h1 hx.1,norm_smul,axis_norm,Real.norm_of_nonneg
    (mul_nonneg hc.le (sub_nonneg.mpr h.le))] at hh
  linarith only [hh,hx.2,mul_lt_of_lt_one_left (sub_pos.mpr h) h1]

theorem radius_model (hc : 0 < c) (h1 : c < 1) {u : E (n+1)} (hu : ‖u‖ = 1) :
    radius c (fun u => 1-c*z u) u = 1 :=
  div_self (weight_pos hc h1 hu).ne'

theorem body_model (hc : 0 < c) (h1 : c < 1) :
    body c (fun u : E (n+1) => 1-c*z u) = unitCap c := by
  ext x
  constructor
  · rintro ⟨u,hu,hz,r,hr,hb,rfl⟩
    rw [radius_model hc h1 hu] at hb
    constructor
    · rw [z_smul,z_sub,z_smul,axis_z,mul_one]
      exact mul_nonneg hr (sub_nonneg.mpr hz)
    · have he : r • (u-c • axial n) + c • axial n =
          r • u + (c * (1-r)) • axial n := by module
      rw [he]
      apply le_trans (norm_add_le _ _)
      rw [norm_smul,norm_smul,axis_norm,hu,Real.norm_of_nonneg hr,
        Real.norm_of_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hb))]
      linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hb) h1.le]
  · intro hx
    by_cases h : x = 0
    · refine ⟨axial n,axis_norm n,by rw [axis_z]; exact h1.le,0,le_rfl,?_,?_⟩
      · rw [radius_model hc h1 (axis_norm _)]
        norm_num
      rw [zero_smul,h]
    let y := x + (c * gaugeC c x) • axial n
    have hg : ‖y‖ = gaugeC c x := gauge_axial hc h1 hx.1
    have hp : 0 < ‖y‖ := hg.symm ▸ gauge_pos hc h1 (norm_pos_iff.mpr h)
    have hu := norm_unit (norm_pos_iff.mp hp)
    refine ⟨unit y,hu,?_,‖y‖,hp.le,?_,?_⟩
    · rw [CapillaryLp.Steiner.unit,z_smul,← div_eq_inv_mul,le_div_iff₀ hp,hg]
      unfold y
      rw [z_add,z_smul,axis_z,mul_one]
      exact le_add_of_nonneg_left hx.1
    · rw [radius_model hc h1 hu,hg]
      exact gauge_unitCap hc h1 hx
    · rw [smul_sub,norm_smul_unit,smul_smul,hg,mul_comm (gaugeC c x)]
      exact (add_sub_cancel_right _ _).symm

end CapillaryBS.Polar
