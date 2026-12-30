import CapillaryBS.Capillary

/-! # Theorem 1.2 -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryLp Linear
variable {θ : ℝ} {Φ : E (n+1) → ℝ}

theorem theorem_1_2 (hn : 0 < n) (hθ : Acute θ)
    (hf : ContDiffOn ℝ 2 Φ (Wide.unitCap n θ)) (hu : UnconditionalOnCap θ Φ)
    (hb : NeumannOnCap θ Φ) :
    coneIntegral θ (fun q => Φ q * (centroLaplacian θ Φ q + 2 * (n+1:ℝ) * Φ q)) ≤
      2 * (n+1:ℝ) * (coneIntegral θ Φ) ^ 2 / coneIntegral θ (fun _ : E (n+1) => 1) :=
  theorem_1_2_of_bound hn hθ
    (productBound hn hθ (generalBound n hθ.cos_pos (cos_acute_lt hθ))) hf hu hb

end CapillaryBS
