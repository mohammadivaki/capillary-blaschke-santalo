import CapillaryBS.ObliqueLimit
import CapillaryBS.ObliqueFrontier
import CapillaryBS.Polar

/-! # The truncated ellipses for obtuse contact angles -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.Oblique
open CapillaryBS.Dual
set_option maxHeartbeats 1500000

variable {n : ℕ} {θ b c t ψ : ℝ}
theorem curve_inj (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) : InjOn (X θ b) (domain θ b) := by
  intro t ht r hr he
  have hh := congrArg (coords θ b) he
  rw [X,X,coords_surface θ hb,coords_surface θ hb] at hh
  have hx : cos t = cos r := congrArg (fun u : E 2 => u 0) hh
  have hy : sin t = sin r := congrArg z hh
  have hd : cos ((t-r)/2*2) = 1 := by
    rw [div_mul_cancel₀ _ (by norm_num),cos_sub,hx,hy,← sq,← sq,cos_sq_add_sin_sq]
  have h := arcsin_lt_pi_div_two.mpr (eta_range hθ hb).2
  have h' : (t-r)/2 ∈ Ioo (-π) π := by
    constructor <;> linarith [ht.1,ht.2,hr.1,hr.2]
  rw [mul_comm,cos_two_mul'] at hd
  rcases lt_trichotomy t r with h0|h0|h0
  · have hs := sin_neg_of_neg_of_neg_pi_lt (by linarith : (t-r)/2 < 0) h'.1
    nlinarith [cos_sq_add_sin_sq ((t-r)/2)]
  · exact h0
  · have hs := sin_pos_of_pos_of_lt_pi (by linarith : 0 < (t-r)/2) h'.2
    nlinarith [cos_sq_add_sin_sq ((t-r)/2)]

theorem endpoints (hθ : θ ∈ Ioo (π/2) π) (hb : 0 < b) :
    z (X θ b (-arcsin (eta θ b))) = 0 ∧ z (X θ b (π + arcsin (eta θ b))) = 0 := by
  have ha := eta_range hθ hb
  simp only [X,z_surface,shift_eq,circle_z,sin_neg,sin_add,sin_pi,cos_pi,
    sin_arcsin (show -1 ≤ eta θ b by linarith [ha.1]) ha.2.le]
  constructor <;> ring

theorem polar_eq {h : E (n+1) → ℝ} (hc : c ∈ Ioo (-1) 0)
    (hp : ∀ u ∈ arc n c, 0 < h u) : polar c h = Polar.body c h := by
  ext x
  constructor
  · rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
    have hr : 0 < Polar.radius c h u := div_pos (ell_pos hc hu) (hp _ hu)
    exact ⟨u,hu.1,hu.2,t*Polar.radius c h u,mul_nonneg ht.1 hr.le,
      mul_le_of_le_one_left hr.le ht.2,rfl⟩
  · rintro ⟨u,hu,hz,r,hr,hle,rfl⟩
    have hp' := hp u ⟨hu,hz⟩
    exact ray_mem hc ⟨hu,hz⟩ hp' hr ((le_div_iff₀ hp').mp hle)

/-- Example 2, pp. 12–14, for the capillary polar body of the truncated ellipse. -/
theorem example_2 (hθ : θ ∈ Ioo (π/2) π) :
    Tendsto (fun b => volume.real (ellipse θ b) * volume.real (Polar.body (cos θ) (support θ b)))
      atTop atTop := by
  refine (product_tendsto hθ).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  rw [polar_eq (cos_range hθ) (fun u hu => support_pos hθ hb hu.1)]

theorem example_2_integral (hθ : θ ∈ Ioo (π/2) π) :
    Tendsto (fun b => volume.real (ellipse θ b) * capIntegral (cos θ) (support θ b))
      atTop atTop := by
  have hc : |cos θ| < 1 := by rw [abs_of_neg (cos_range hθ).2]; linarith [(cos_range hθ).1]
  refine (example_2 hθ).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  rw [Polar.volume_body_abs hc (support_continuous θ b) (fun _ hu _ => support_pos hθ hb hu)]

end CapillaryBS.Oblique
