import CapillaryBS.ExampleOnePoints

/-! # Example 1, p. 12. Unboundedness for obtuse angles in every dimension -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.ExampleOne
open CapillaryBS.Dual CapillaryBS.Oblique CapillaryLp.Steiner
variable {n : ℕ} {θ b c t l H r : ℝ} {x y u : E (n+1)}

/-- The three pieces join in a C¹,¹ free surface. The defining function
is smooth near the contact line. -/
theorem regularity (hn : 0 < n) (hθ : θ ∈ Ioo (π/2) π) (hb : 1 ≤ b) :
    let c := cos θ
    let F := energy (spine n (low c b) (b^n))
    IsCompact (body n c b) ∧ Convex ℝ (body n c b) ∧
    Supports c (sheet n c b) (h c b) ∧
    ContDiff ℝ 1 F ∧ LipschitzWith 1 (gradient F) ∧
    (∀ x, x ∈ sheet n c b ↔ F x = (b⁻¹)^2/2 ∧ 0 ≤ z x) ∧
    (∀ x ∈ sheet n c b, gradient F x ≠ 0 ∧ ‖normal c b x‖ = 1 ∧
      x ∈ Convex.supportFaceSet (body n c b) (normal c b x)) ∧
    (∃ x ∈ sheet n c b, z x = 0) ∧
    (∀ x ∈ sheet n c b, z x = 0 → ContDiffAt ℝ ∞ F x ∧ z (normal c b x) = c) := by
  have hc := cos_range hθ
  exact ⟨body_compact _ _ _,body_convex _ _ _,sheet_supports n hc hb,
    (energy_C11 _).1,(energy_C11 _).2,fun _ => sheet_level hb,
    fun _ hx => ⟨sheet_regular hb hx,normal_unit hb hx,normal_outward hb hx⟩,
    contact_exists hn hc hb,fun _ _ hz => ⟨smooth_at_rim hc hb hz,contact_angle hc hb hz⟩⟩

theorem example_1 (hn : 0 < n) (hθ : θ ∈ Ioo (π/2) π) :
    Tendsto (fun b => volume.real (body n (cos θ) b) *
      volume.real (Polar.body (cos θ) (h (n:=n) (cos θ) b))) atTop atTop :=
  product_limit hn (cos_range hθ)

theorem example_1_integral (hn : 0 < n) (hθ : θ ∈ Ioo (π/2) π) :
    Tendsto (fun b => volume.real (body n (cos θ) b) *
      capIntegral (cos θ) (h (n:=n) (cos θ) b)) atTop atTop := by
  have hc := cos_range hθ
  have hc' : |cos θ| < 1 := by rw [abs_of_neg hc.2]; linarith [hc.1]
  refine (example_1 hn hθ).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
  rw [Polar.volume_body_abs hc' (h_cont n _ b) (fun u hv hz => h_pos hc hb ⟨hv,hz⟩)]

end CapillaryBS.ExampleOne
