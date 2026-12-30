import CapillaryBS.Statement
import CapillaryBS.Pairing
import PaperLib.Geometry.Convex.Polar

/-! # Unconditional convex bodies and their gauges -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

variable {K : ConvexBody (E d)} {x y : E d}

theorem mem_of_support (h : ∀ u, ⟪x,u⟫ ≤ K.innerSupportFun u) : x ∈ K := by
  by_contra hx
  obtain ⟨f,a,ha,hf⟩ := geometric_hahn_banach_point_closed K.convex K.isCompact.isClosed hx
  let v := (InnerProductSpace.toDual ℝ (E d)).symm f
  obtain ⟨y,hy,he⟩ := K.exists_mem_inner_eq_innerSupportFun (-v)
  have hu := (h (-v)).trans_eq he.symm
  rw [inner_neg_right,inner_neg_right,real_inner_comm v x,real_inner_comm v y] at hu
  unfold v at hu
  rw [InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply] at hu
  linarith [hf y hy]

def Invariant (S : Set (E d)) : Prop :=
  ∀ x ∈ S, ∀ y : E d, (∀ i, |x i|=|y i|) → y ∈ S

theorem flip_inner (h : ∀ i, |x i|=|y i|) (v : E d) :
    ∃ w : E d, (∀ i, |v i|=|w i|) ∧ ⟪y,v⟫ = ⟪x,w⟫ := by
  refine ⟨WithLp.toLp 2 (fun i => if x i = y i then v i else -v i), ?_, ?_⟩
  · intro i
    simp only
    split <;> simp
  · rw [dot,dot]
    apply Finset.sum_congr rfl
    intro i _
    simp only
    split_ifs with he
    · rw [he]
    · rw [(abs_eq_abs.mp (h i)).resolve_left he,neg_mul_neg]

theorem Unconditional.invariant (hs : Unconditional K) : Invariant (K : Set (E d)) := by
  intro x hx y h
  apply mem_of_support
  intro u
  obtain ⟨w,hw,he⟩ := flip_inner h u
  rw [he,hs _ _ hw]
  exact ConvexBody.inner_le_innerSupportFun _ hx

theorem Invariant.support (hs : Invariant (K : Set (E d))) : Unconditional K := by
  have H : ∀ x y : E d, (∀ i, |x i|=|y i|) → K.innerSupportFun y ≤ K.innerSupportFun x := by
    intro x y he
    refine ConvexBody.innerSupportFun_le_iff.mpr fun v hv => ?_
    obtain ⟨w,hw,he'⟩ := flip_inner he v
    rw [real_inner_comm,he',real_inner_comm]
    exact ConvexBody.inner_le_innerSupportFun x (hs _ hv _ hw)
  exact fun x y h => le_antisymm (H y x (fun i => (h i).symm)) (H x y h)

theorem Unconditional.center (hs : Unconditional K)
    (hi : (interior (K : Set (E d))).Nonempty) : (0:E d) ∈ interior (K:Set (E d)) := by
  obtain ⟨x,hx⟩ := hi
  have hn : -x ∈ interior (K:Set (E d)) := by
    apply mem_interior_iff_mem_nhds.mpr
    have hu := continuous_neg.continuousAt.preimage_mem_nhds
      (x := -x) (t := (K : Set (E d))) (by simpa using mem_interior_iff_mem_nhds.mp hx)
    exact Filter.mem_of_superset hu (fun y hy => hs.invariant (-y) hy y (by simp))
  have hm := K.convex.interior hx hn (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simpa using hm

theorem body_gauge_cont (h0 : (0:E d) ∈ interior (K:Set (E d))) :
    Continuous (gauge (K:Set (E d))) :=
  continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp h0)

theorem body_gauge_pos (h0 : (0:E d) ∈ interior (K:Set (E d))) (hx : x ≠ 0) :
    0 < gauge (K:Set (E d)) x :=
  (gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0))
    ((NormedSpace.isVonNBounded_iff ℝ).mpr K.isCompact.isBounded)).mpr hx

theorem support_cont (h0 : (0:E d) ∈ interior (K:Set (E d))) :
    Continuous K.innerSupportFun := by
  rw [← funext (K.gauge_polarBody_eq_innerSupportFun h0)]
  exact body_gauge_cont (K.zero_mem_interior_polarBody h0)

theorem support_pos (h0 : (0:E d) ∈ interior (K:Set (E d))) (hx : x ≠ 0) :
    0 < K.innerSupportFun x := by
  rw [← K.gauge_polarBody_eq_innerSupportFun h0]
  exact body_gauge_pos (K.zero_mem_interior_polarBody h0) hx

theorem gauge_mem_iff (h0 : (0:E d) ∈ interior (K:Set (E d))) :
    gauge (K:Set (E d)) x ≤ 1 ↔ x ∈ K := by
  rw [gauge_le_one_iff_mem_closure K.convex (mem_interior_iff_mem_nhds.mp h0),
    K.isCompact.isClosed.closure_eq]
  rfl

theorem Unconditional.gauge_eq (hs : Unconditional K)
    (h0 : (0:E d) ∈ interior (K:Set (E d))) (h : ∀ i, |x i|=|y i|) :
    gauge (K:Set (E d)) x = gauge (K:Set (E d)) y := by
  have hp : Invariant (K.polarBody h0 : Set (E d)) := by
    intro v hv w hw
    apply ConvexBody.mem_polarBody.mpr
    apply ConvexBody.innerSupportFun_le_iff.mp
    rw [← hs _ _ hw]
    exact ConvexBody.innerSupportFun_le_iff.mpr (ConvexBody.mem_polarBody.mp hv)
  rw [K.gauge_eq_innerSupportFun_polarBody h0,K.gauge_eq_innerSupportFun_polarBody h0]
  exact hp.support x y h

end CapillaryBS
