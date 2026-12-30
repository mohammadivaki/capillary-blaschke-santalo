import CapillaryBS.Statement
import CapillaryBS.DualJacobian

/-! # The rim of the cap is null for spherical measure. -/

noncomputable section
open Real Set MeasureTheory Filter Topology CapillaryLp.Steiner CapillaryBS.Dual
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS.Polar
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

theorem convex_cone (hc : 0 < c) : Convex ℝ {y : E (n+1) | c*‖y‖ ≤ z y} := by
  intro x hx y hy a b ha hb _
  change c * ‖x‖ ≤ z x at hx
  change c * ‖y‖ ≤ z y at hy
  change c * ‖a • x + b • y‖ ≤ z (a • x + b • y)
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hc.le)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
    abs_of_nonneg hb,z_add,z_smul,z_smul]
  linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

theorem cone_frontier (hc : 0 < c) (h1 : c < 1) (hx : z x = c*‖x‖) :
    x ∈ frontier {y | c*‖y‖ ≤ z y} := by
  refine ⟨subset_closure hx.ge,?_⟩
  intro h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let t := r/2
  have ht : 0 < t := by unfold t; positivity
  have hn : ‖t • axial n‖ = t := by
    rw [norm_smul,axis_norm,Real.norm_eq_abs,abs_of_pos ht,mul_one]
  have hb' : x - t • axial n ∈ Metric.ball x r := by
    rw [Metric.mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,hn]
    unfold t
    linarith
  have hh : c*‖x-t • axial n‖ ≤ z (x-t • axial n) := hb hb'
  rw [z_sub,z_smul,axis_z,hx] at hh
  have hl := norm_sub_norm_le x (t • axial n)
  rw [hn] at hl
  linarith only [hh,mul_le_mul_of_nonneg_left hl hc.le,mul_lt_mul_of_pos_right h1 ht]

theorem angular_level_null (hc : 0 < c) (h1 : c < 1) :
    angular (E (n+1)) {u | z u = c} = 0 := by
  have hm := measurableSet_eq_fun (z_cont n).measurable (measurable_const (a := c))
  rw [angular_apply hm,Measure.toSphere_apply' _ (measurable_subtypeVal hm)]
  suffices hh : volume (Ioo (0:ℝ) 1 • (Subtype.val ''
      (Subtype.val ⁻¹' {u : E (n+1) | z u = c} : Set (Metric.sphere (0:E (n+1)) 1)))) = 0 by
    rw [hh,mul_zero]
  apply measure_mono_null _ ((convex_cone (n := n) hc).addHaar_frontier volume)
  rintro _ ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
  have hn : ‖(u : E (n+1))‖ = 1 := by simp
  change z (u : E (n+1)) = c at hu
  apply cone_frontier hc h1
  rw [z_smul,hu,norm_smul,hn,Real.norm_eq_abs,abs_of_pos hr.1,mul_one,mul_comm]

end CapillaryBS.Polar
