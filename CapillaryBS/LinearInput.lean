import CapillaryBS.Basic
import CapillaryLp.SphericalVolume
import CapillaryLp.Area

/-! # The capillary Blaschke–Santaló inequality in the affine chart -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

/-- Unconditionality in the horizontal coordinates. -/
def Unconditional (R : ℝ) (u : E n → ℝ) : Prop :=
  ∀ x ∈ disk n R, ∀ y ∈ disk n R, (∀ i, |x i| = |y i|) → u x = u y

/-- The polar volume in the translated cap coordinates of p. 3. -/
def polar (R : ℝ) (u : E n → ℝ) : ℝ :=
  (∫ q in translatedCap n R,
    (model R (coordinates R q) / u (coordinates R q)) ^ (n+1) *
      ell R (coordinates R q) ∂μHE[n]) / (n+1:ℝ)

/-- The second inequality of Theorem 1.1 at R = tan θ. -/
def ProductBound (n : ℕ) (R : ℝ) : Prop :=
  ∀ u : E n → ℝ, Cap R u → Positive R u → Unconditional R u →
    volume.real (solid R u : Set (E (n+1))) * polar R u ≤
      volume.real (solid R (model (n:=n) R) : Set (E (n+1))) ^ 2

end CapillaryBS.Linear
