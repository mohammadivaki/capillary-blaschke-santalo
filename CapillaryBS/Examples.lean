import CapillaryBS.ExampleOne
import CapillaryBS.ObliqueIntegral

/-! # The two unbounded volume products in §3

Both statements use the support function of the actual body. Its
two explicit formulas are established in the corresponding examples.
-/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open Oblique
variable {θ b : ℝ}

def supportOf (K : Set (E d)) (u : E d) := sSup ((fun x => ⟪x,u⟫) '' K)

def capillaryPolar (c : ℝ) (K : Set (E (n+1))) := Polar.body c (supportOf K)

theorem polar_eq_of_support {K : Set (E (n+1))} {h : E (n+1) → ℝ}
    (hs : Supports c K h) : capillaryPolar c K = Polar.body c h := by
  ext x
  apply exists_congr
  intro u
  refine and_congr_right (fun hu => and_congr_right (fun hz => ?_))
  have he : supportOf K u = h u := (hs u ⟨hu,hz⟩).csSup_eq
  simp only [Polar.radius,he]

theorem example_1 (hn : 0 < n) (hθ : θ ∈ Ioo (π/2) π) :
    Tendsto (fun b => volume.real (ExampleOne.body n (cos θ) b) *
      volume.real (capillaryPolar (cos θ) (ExampleOne.body n (cos θ) b))) atTop atTop := by
  apply (ExampleOne.example_1 hn hθ).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
  rw [polar_eq_of_support (ExampleOne.supports n (cos_range hθ) hb)]

/-- The truncated ellipse is smooth and strictly convex along its free
boundary. Its normal image is precisely the closed arc of admissible normals. -/
theorem ellipse_geometry (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) :
    IsCompact (ellipse θ b) ∧ Convex ℝ (ellipse θ b) ∧ (interior (ellipse θ b)).Nonempty ∧
    ContDiff ℝ ∞ (X θ b) ∧ InjOn (X θ b) (domain θ b) ∧
    X θ b '' domain θ b ⊆ frontier (ellipse θ b) ∧
    frontier (ellipse θ b) ∩ {x | 0 < z x} ⊆ X θ b '' domain θ b ∧
    N b '' domain θ b = arc 1 (cos θ) ∧
    Supports (cos θ) (ellipse θ b) (support θ b) ∧
    (∀ t ∈ domain θ b, 0 < ‖deriv (X θ b) t‖ ∧ ‖N b t‖ = 1 ∧
      ⟪deriv (X θ b) t,N b t⟫ = 0 ∧ 0 < -⟪deriv (deriv (X θ b)) t,N b t⟫ ∧
      (∀ x ∈ ellipse θ b, ⟪x,N b t⟫ ≤ ⟪X θ b t,N b t⟫) ∧
      (z (X θ b t) = 0 ↔ ⟪N b t,axial 1⟫ = cos θ)) :=
  ⟨ellipse_compact θ b,ellipse_convex θ b,ellipse_nonempty_interior hθ hb,smooth θ b,
    curve_inj hθ hb,curve_boundary hθ hb,boundary_curve hθ hb,normal_range hθ hb,
    ellipse_support hθ hb,fun t _ => ⟨regular θ hb t,N_norm hb t,normal_orthogonal θ hb t,
      strict_convexity θ hb t,normal_outward θ hb t,contact_angle hθ hb t⟩⟩

theorem example_2 (hθ : θ ∈ Ioo (π/2) π) :
    Tendsto (fun b => volume.real (ellipse θ b) *
      volume.real (capillaryPolar (cos θ) (ellipse θ b))) atTop atTop := by
  apply (Oblique.example_2_via_integral hθ).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  rw [polar_eq_of_support (ellipse_support hθ hb)]

end CapillaryBS
