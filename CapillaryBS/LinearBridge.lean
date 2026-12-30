import CapillaryBS.LinearDouble

/-! # From the general volume inequality to the capillary inequality -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

open Double Steiner

theorem angular_chart_integral (hθ : Acute θ) (G : E (n+1) → ℝ) :
    (∫ q in {q | Real.cos θ ≤ z q}, G q ∂angular (E (n+1))) =
      ∫ x in disk n (Real.tan θ), sphericalDensity x * G (direction x) := by
  have he : {q : E (n+1) | Real.cos θ ≤ z q} =ᵐ[angular (E (n+1))]
      normalCap n (Real.tan θ) := by
    filter_upwards [angular_sphere] with q hq
    change Real.cos θ ≤ z q ↔ q ∈ normalCap n (Real.tan θ)
    simp only [mem_normalCap hθ,hq,eq_self,true_and,height_last,z]
  rw [Measure.restrict_congr_set he,← push_angular,push,(direction_meas n).integral_map,
    integral_withDensity_eq_integral_toReal_smul₀
      ((sphericalDensity_cont n _).aemeasurable measurableSet_closedBall).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
  rw [ENNReal.toReal_ofReal (sphericalDensity_pos _).le,smul_eq_mul]

theorem ell_direction (hθ : Acute θ) (x : E n) :
    1 - Real.cos θ * z (direction x) = ell (Real.tan θ) x := by
  rw [z,← height_last,direction_vertical,ell,support,model,
    Real.inv_sqrt_one_add_tan_sq hθ.cos_pos]
  have hw := (w_pos x).ne'
  field_simp

theorem capIntegral_polar (hθ : Acute θ) (h : E (n+1) → ℝ)
    (hs : ∀ x ∈ disk n (Real.tan θ), h (direction x) = support u x) :
    capIntegral (Real.cos θ) h = polar (Real.tan θ) u := by
  let R := Real.tan θ
  let G (x : E n) := (model R x / u x) ^ (n+1) * ell R x
  rw [capIntegral,polar,angular_chart_integral hθ,translated_integral n R G]
  congr 1
  refine setIntegral_congr_fun (disk_compact n _).measurableSet fun x hx => ?_
  have hw := (w_pos x).ne'
  unfold G
  rw [hs x hx,ell_direction hθ,pow_succ (ell (Real.tan θ) x) (n+1),
    mul_div_right_comm, ← div_pow, ell,support,support,div_div_div_cancel_right₀ hw]

theorem reflected_polar (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u) :
    capIntegral (Real.cos θ) (reflected (solid (Real.tan θ) u)).innerSupportFun =
      polar (Real.tan θ) u :=
  capIntegral_polar hθ _ (fun _ hx => patch_support (reflected_patch hn hθ.tan_pos hu) hx)

theorem productBound (hn : 0 < n) (hθ : Acute θ) (hBS : GeneralBound n (Real.cos θ)) :
    ProductBound n (Real.tan θ) := by
  intro u hu hp hs
  have h := hBS _ (reflected_interior hn hθ.tan_pos hu hp)
    (reflected_unconditional hn hθ.tan_pos hu hs)
  rw [reflected_volume hn hθ.tan_pos hu, reflected_polar hn hθ hu, ← model_eq_unitCap hn hθ] at h
  exact h

end CapillaryBS.Linear
