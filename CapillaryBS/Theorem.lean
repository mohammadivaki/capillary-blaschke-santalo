import CapillaryBS.Capillary
import CapillaryBS.SurfacePolar

/-! # The capillary Blaschke–Santaló inequality, Theorem 1.1 -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryLp
variable {θ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)} {ν : E (n+1) → E (n+1)}

/-- In the affine chart the factor w between the ordinary and spherical
support is invariant under every horizontal reflection. -/
theorem affine_unconditional (hθ : Acute θ) {u : E n → ℝ}
    (hs : Linear.UnconditionalOnCap θ (Wide.capSupport θ Γ ν))
    (ha : Wide.AffineSupport θ (Wide.capSupport θ Γ ν) u) :
    Linear.Unconditional (tan θ) u := by
  have H := Linear.pull_unconditional hθ hs ha.value
  intro x hx y hy he
  have hw : w x = w y := by
    simp only [w,real_inner_self_eq_norm_sq,norm_abs_eq he]
  have h := H x hx y hy he
  rw [support,support,hw] at h
  exact (div_left_inj₀ (w_pos y).ne').mp h

/-- Starting with the hypersurface, its enclosed body and its outer unit
normal, we pass to the inverse Gauss map, reflect the body, and apply (2.4).
The equality statement is an equality of hypersurfaces. -/
theorem theorem_1_1 (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (hs : Linear.UnconditionalOnCap θ (Wide.capSupport θ Γ ν)) :
    volume.real (K : Set (E (n+1))) * volume.real (surfacePolar θ Γ ν) ≤
      volume.real (unitCap (n:=n) (cos θ))^2 ∧
    (volume.real (K : Set (E (n+1))) * volume.real (surfacePolar θ Γ ν) =
      volume.real (unitCap (n:=n) (cos θ))^2 ↔
      ∃ t : ℝ, 0 < t ∧ Γ = t • Wide.unitCap n θ) := by
  obtain ⟨u,hu,_,hΓ,hK,ha⟩ := Wide.affine_of_surface h hn hθ
  have he := affine_unconditional hθ hs ha
  have hp := positive_of_symm hn hθ.tan_pos hu he
  have H := cap_product hn hθ hu he
  rw [surfacePolar_volume hn hθ h hu hp hK,hK,hΓ]
  refine ⟨H.1,fun e => ?_,?_⟩
  · obtain ⟨t,ht,ht'⟩ := H.2 e
    exact ⟨t,ht,(round_iff hn hθ hu ht).mpr ht'⟩
  · rintro ⟨t,ht,ht'⟩
    exact round_product hn hθ hu ht ht'

end CapillaryBS
