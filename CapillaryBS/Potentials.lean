import CapillaryBS.Cylindrical
import CapillaryBS.FunctionalGeneral

/-! # The hypotheses on the convex potentials in §2.1 -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

variable {K : ConvexBody (E d)}

theorem convex_potential (h0 : (0:E d) ∈ interior (K:Set (E d))) :
    ConvexOn ℝ univ (potential K) := by
  let g := gauge (K : Set (E d))
  have hg : ConvexOn ℝ univ g := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb _
    have H := gauge_add_le K.convex (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0))
      (a • x) (b • y)
    rw [gauge_smul_of_nonneg ha,gauge_smul_of_nonneg hb] at H
    exact H
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  have H := (hg.pow (fun x _ => gauge_nonneg x) 2).2 hx hy ha hb hab
  simp only [Pi.pow_apply,smul_eq_mul,g] at H
  simp only [potential,smul_eq_mul]
  linarith

theorem homogeneous_potential (K : ConvexBody (E d)) {t : ℝ} (ht : 0 ≤ t) (x : E d) :
    potential K (t • x) = t^2 * potential K x := by
  rw [potential,potential,gauge_smul_of_nonneg ht,smul_eq_mul,mul_pow,mul_div_assoc]

theorem unconditional_potential (h0 : (0:E d) ∈ interior (K:Set (E d))) (hs : Unconditional K)
    {x y : E d} (he : ∀ i, |x i|=|y i|) : potential K x = potential K y := by
  rw [potential,potential,hs.gauge_eq h0 he]

theorem strict_lens (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    StrictConvex ℝ (lens n hc h1 : Set (E (n+1))) := by
  rw [lens,ConvexBody.coe_interOfZeroMemInterior,ConvexBody.coe_closedBall,
    ConvexBody.coe_closedBall]
  exact (strictConvex_closedBall ℝ _ _).inter (strictConvex_closedBall ℝ _ _)

theorem dual_model (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    dualPotential (lens n hc h1) = Dual.Vstar c := by
  ext y
  rw [dualPotential,support_lens,Dual.height_sq hc h1]

theorem support_lens_smooth (hc : 0 < c) (h1 : c < 1) {y : E (n+1)} (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (lens n hc h1).innerSupportFun y := by
  let K := lens n hc h1
  have h0 := lens_center n hc h1
  have H : ContDiff ℝ 1 (dualPotential K) := by
    rw [show K = lens n hc h1 from rfl,dual_model]
    exact (Dual.lemma_2_2 hc h1).1
  have he : K.innerSupportFun = fun v => √(2 * dualPotential K v) := by
    ext v
    have hn : 0 ≤ K.innerSupportFun v := by
      simpa using ConvexBody.inner_le_innerSupportFun v (interior_subset h0)
    rw [dualPotential,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),Real.sqrt_sq hn]
  change ContDiffAt ℝ 1 K.innerSupportFun y
  rw [he]
  apply (contDiffAt_const.mul H.contDiffAt).sqrt
  have hp : 0 < K.innerSupportFun y := support_pos h0 hy
  unfold dualPotential
  positivity

end CapillaryBS
