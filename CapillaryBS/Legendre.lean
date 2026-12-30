import CapillaryBS.Body
import CapillaryBS.Functional

/-! # The pair of Legendre transforms on p. 8 -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

variable {K : ConvexBody (E d)}

def potential (K : ConvexBody (E d)) (x : E d) := gauge (K : Set (E d)) x ^ 2 / 2
def dualPotential (K : ConvexBody (E d)) (y : E d) := K.innerSupportFun y ^ 2 / 2

theorem fenchel (h0 : (0:E d) ∈ interior (K:Set (E d))) (x y : E d) :
    ⟪x,y⟫ ≤ potential K x + dualPotential K y := by
  let t := gauge (K : Set (E d)) x
  have he : ⟪x,y⟫ ≤ t * K.innerSupportFun y := by
    by_cases hz : x = 0
    · simp [t,hz]
    have ht := body_gauge_pos h0 hz
    obtain ⟨v,hv,he⟩ := (ConvexBody.gauge_le_iff_mem_smul h0 ht).mp le_rfl
    conv_lhs => rw [← he,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (ConvexBody.inner_le_innerSupportFun y hv) ht.le
  unfold potential dualPotential
  unfold t at he
  nlinarith [sq_nonneg (gauge (K : Set (E d)) x - K.innerSupportFun y)]

theorem legendre (h0 : (0:E d) ∈ interior (K:Set (E d))) (y : E d) :
    IsGreatest (Set.range fun x => ⟪x,y⟫ - potential K x) (dualPotential K y) := by
  have hu : ∀ x, ⟪x,y⟫ - potential K x ≤ dualPotential K y :=
    fun x => by linarith only [fenchel h0 x y]
  refine ⟨?_,by rintro _ ⟨x,rfl⟩; exact hu x⟩
  obtain ⟨u,hu',he⟩ := K.exists_mem_inner_eq_innerSupportFun y
  have hn : 0 ≤ K.innerSupportFun y := by
    simpa using ConvexBody.inner_le_innerSupportFun y (interior_subset h0)
  refine ⟨K.innerSupportFun y • u,le_antisymm (hu _) ?_⟩
  dsimp only
  rw [potential,dualPotential,real_inner_smul_left,he,gauge_smul_of_nonneg hn,smul_eq_mul,
    mul_pow]
  have hg := pow_le_pow_left₀ (gauge_nonneg u) (gauge_mem_iff h0 |>.mpr hu') 2
  nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (K.innerSupportFun y))]

theorem body_functional {K : ConvexBody (E (n+1))} (hc : 0 < c) (h1 : c < 1)
    (h0 : (0:E (n+1)) ∈ interior (K:Set _)) :
    mass (potential K) * mass (dualPotential K ∘ DV c) ≤ mass (V (n:=n) c) ^ 2 ∧
    (mass (potential K) * mass (dualPotential K ∘ DV c) = mass (V (n:=n) c) ^ 2 →
      ∃ w, ∀ x ∈ pos (n+1), potential K x = V c (diag (ex w) x)) := by
  have hp : Continuous (potential K) := ((body_gauge_cont h0).pow 2).div_const _
  have hd : Continuous (dualPotential K) := ((support_cont h0).pow 2).div_const _
  have hf (x y : E (n+1)) : ⟪x,y⟫ ≤ potential K x + dualPotential K y := by
    have H := (legendre h0 y).2 (show ⟪x,y⟫ - potential K x ∈
      Set.range (fun u => ⟪u,y⟫ - potential K u) from ⟨x,rfl⟩)
    linarith only [H]
  have H := inequality_23 hc h1 hp hd hf
  exact ⟨H.1,H.2 (by simp [potential])⟩

end CapillaryBS
