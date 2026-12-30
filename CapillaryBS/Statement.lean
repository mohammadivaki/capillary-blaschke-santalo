import CapillaryBS.Basic
import CapillaryBS.Coordinates
import CapillaryLp.PolarVolume
import PaperLib.Geometry.Convex.SupportFunction

/-! # The bodies and the spherical integral in Theorem 1.1 -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

def unitCap (c : ℝ) : Set (E (n+1)) :=
  {x | 0 ≤ z x ∧ ‖x+c•axial n‖ ≤ 1}

def capIntegral (c : ℝ) (h : E (n+1) → ℝ) : ℝ :=
  (∫ u in {u | c ≤ z u}, (1-c*z u)^(n+2) / h u^(n+1)
    ∂CapillaryLp.Steiner.angular (E (n+1))) / (n+1:ℝ)

def Unconditional (K : ConvexBody (E d)) : Prop :=
  ∀ x y : E d, (∀ i, |x i|=|y i|) → K.innerSupportFun x=K.innerSupportFun y

def GeneralBound (n : ℕ) (c : ℝ) : Prop :=
  ∀ K : ConvexBody (E (n+1)), (0:E (n+1)) ∈ interior (K:Set _) → Unconditional K →
    volume.real (K : Set (E (n+1))) / 2 * capIntegral c K.innerSupportFun ≤
      (volume.real (unitCap (n:=n) c))^2

end CapillaryBS
