import CapillaryBS.ExampleOneSurface
import CapillaryBS.ExampleOnePolar

/-! # The capillary boundary condition -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.ExampleOne
open CapillaryBS.Dual CapillaryBS.Oblique CapillaryLp.Steiner
variable {n : ℕ} {θ b c t l H r : ℝ} {x y u : E (n+1)}

theorem projection_lower (hl : l ≤ H) (hx : z x ≤ l) :
    gap (spine n l H) x = x - l • axial n := by
  have he : l • axial n ∈ Convex.supportFaceSet (spine n l H : Set (E (n+1)))
      (x - l • axial n) := by
    refine ⟨(mem_spine hl).mpr ⟨l,left_mem_Icc.mpr hl,rfl⟩,fun p hp => ?_⟩
    obtain ⟨t,ht,rfl⟩ := (mem_spine hl).mp hp
    rw [real_inner_smul_left,real_inner_smul_left,ax_inner,z_sub,z_smul,axis_z,mul_one]
    exact mul_le_mul_of_nonpos_right ht.1 (sub_nonpos.mpr hx)
  simpa only [add_sub_cancel] using gap_add he

theorem smooth_at_rim (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) (hx : z x = 0) :
    ContDiffAt ℝ ∞ (energy (spine n (low c b) (b^n))) x := by
  have hs : ContDiff ℝ ∞ (fun q : E (n+1) => ‖q - low c b • axial n‖ ^ 2 / 2) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const 2
  apply hs.contDiffAt.congr_of_eventuallyEq
  have hz : z x < low c b := hx.trans_lt (low_pos hc hb)
  filter_upwards [(z_cont n).continuousAt.eventually (gt_mem_nhds hz)] with q hq
  rw [energy,projection_lower (low_le n hc hb) (le_of_lt hq)]

theorem contact_angle (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) (hx : z x = 0) :
    z (normal c b x) = c := by
  have hp : 0 < b := by linarith
  rw [normal,z_smul,projection_lower (low_le n hc hb) (hx.trans_le (low_pos hc hb).le),
    z_sub,hx,z_smul,axis_z,low]
  field_simp
  ring

theorem contact_exists (hn : 0 < n) (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) :
    ∃ x ∈ sheet n c b, z x = 0 := by
  obtain ⟨u,hu,hz⟩ := direction_exists hn hc.1 hc.2
  let x := low c b • axial n + b⁻¹ • u
  have hx : z x = 0 := by
    unfold x
    rw [z_add,z_smul,z_smul,hz,axis_z,low]
    ring
  have hp : 0 < b⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨x,⟨(mem_frontier_capsule hp).mpr ?_,hx.ge⟩,hx⟩
  rw [projection_lower (low_le n hc hb) (hx.trans_le (low_pos hc hb).le)]
  simp [x,norm_smul,hu,Real.norm_of_nonneg hp.le]

end CapillaryBS.ExampleOne
