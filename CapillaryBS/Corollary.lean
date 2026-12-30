import CapillaryBS.General
import CapillaryBS.Jensen
import CapillaryBS.LensUnique
/-! # Corollary 2.5, including rigidity for both integrals -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

variable {K : ConvexBody (E (n+1))} {α : ℝ}

theorem corollary_2_5 (hc : 0 < c) (h1 : c < 1) (hs : Unconditional K)
    (hv : volume.real (K : Set (E (n+1))) = volume.real (lens n hc h1 : Set (E (n+1))))
    (hα : -(n+1:ℝ) < α) (hα' : α < 0) :
    Jensen.entropy c α K.innerSupportFun ≤ Jensen.entropy c α (Jensen.weight (n:=n) c) ∧
    Jensen.entropy c α (Jensen.weight (n:=n) c) =
      (∫ u, Jensen.weight c u ∂Jensen.surface c n) ∧
    Jensen.logMoment c (Jensen.weight (n:=n) c) ≤ Jensen.logMoment c K.innerSupportFun ∧
    ((Jensen.entropy c α K.innerSupportFun = Jensen.entropy c α (Jensen.weight (n:=n) c) ∨
      Jensen.logMoment c K.innerSupportFun = Jensen.logMoment c (Jensen.weight (n:=n) c)) →
      K = lens n hc h1) := by
  rw [lens_volume] at hv
  obtain ⟨hp,hl,he⟩ := Jensen.corollary_2_5 hc h1 (generalBound n hc h1) hs hv hα hα'
  exact ⟨hp,Jensen.entropy_model hc h1 α,hl,fun H => lens_unique hc h1 hs hv (he H)⟩

end CapillaryBS
