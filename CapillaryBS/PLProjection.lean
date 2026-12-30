import CapillaryBS.PLTranslation

/-! # The translation of each projection and the centroid -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology
namespace CapillaryBS.PL
set_option maxHeartbeats 1300000

variable {d : ℕ} {f g h : E d → ℝ}

variable {e : E d}

def ρ (f : E d → ℝ) : Measure (E d) :=
  volume.withDensity fun x => ENNReal.ofReal (f x)

theorem Density.measure (F : Density f) {S : Set (E d)} (hS : MeasurableSet S) :
    ρ f S = ENNReal.ofReal (∫ x in S, f x) := by
  rw [ρ, withDensity_apply _ hS,
    ofReal_integral_eq_lintegral_ofReal F.int.integrableOn (Eventually.of_forall fun x =>
      (F.pos x).le)]

theorem Density.total (F : Density f) : (ρ f).real univ = ∫ x, f x := by
  rw [measureReal_def,F.measure MeasurableSet.univ,setIntegral_univ,
    ENNReal.toReal_ofReal F.mass_pos.le]

theorem Density.finite (F : Density f) : IsFiniteMeasure (ρ f) := by
  constructor
  rw [F.measure MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

theorem Density.int_id (F : Density f) (mf : Integrable (fun x => ‖x‖ * f x)) :
    Integrable (fun x => x) (ρ f) := by
  apply (integrable_norm_iff (by fun_prop)).1
  rw [ρ, integrable_withDensity_iff_integrable_smul' F.cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (F.pos _).le, mul_comm] using mf

theorem Density.proj (F : Density f) (e : E d) (c a : ℝ) :
    ((ρ f).map (fun x => ⟪x,e⟫ + c)) (Iic a) = ENNReal.ofReal (mass f e (a-c)) := by
  have he : (fun x => ⟪x,e⟫ + c) ⁻¹' Iic a = half e (a-c) := by
    ext x
    change ⟪x,e⟫ + c ≤ a ↔ ⟪x,e⟫ ≤ a - c
    exact le_sub_iff_add_le.symm
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,he,F.measure (measurable_half e _)]
  rfl

theorem Triple.projection (T : Triple f g h) (he : e ≠ 0) :
    ∃ c : ℝ, (ρ f).map (fun x => ⟪x,e⟫ + c) = (ρ h).map (fun x => ⟪x,e⟫) := by
  let := T.first.finite
  obtain ⟨c,hc⟩ := T.shift he
  refine ⟨c,Measure.ext_of_Iic _ _ ?_⟩
  intro a
  rw [T.first.proj e c a,hc,sub_add_cancel]
  simpa only [add_zero,sub_zero] using (T.third.proj e 0 a).symm

def center (f : E d → ℝ) := ((ρ f).real univ)⁻¹ • (∫ x, x ∂ρ f)

private theorem projected_center (F : Density f) (mf : Integrable (fun x => ‖x‖ * f x))
    (e : E d) : (∫ x, ⟪x,e⟫ ∂ρ f) = (ρ f).real univ * ⟪center f,e⟫ := by
  simp_rw [center, real_inner_smul_left, real_inner_comm e _]
  rw [integral_inner (F.int_id mf) e, mul_inv_cancel_left₀]
  rw [F.total]
  exact F.mass_pos.ne'

/-- By comparison of first moments, the shift in each projection equals
the projection of the difference of the two centroids. -/
theorem Triple.center_projection (T : Triple f g h) (he : e ≠ 0)
    (mf : Integrable (fun x => ‖x‖ * f x)) (mh : Integrable (fun x => ‖x‖ * h x)) :
    (ρ f).map (fun x => ⟪x + (center h - center f),e⟫) =
      (ρ h).map (fun x => ⟪x,e⟫) := by
  let := T.first.finite
  obtain ⟨c,hc⟩ := T.projection he
  have hv := congrArg (fun μ : Measure ℝ => ∫ y, y ∂μ) hc
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    integral_add ((T.first.int_id mf).inner_const (𝕜 := ℝ) e) (integrable_const c),
    projected_center T.first mf,projected_center T.third mh,integral_const,smul_eq_mul,
    T.first.total,T.left,T.third.total,← mul_add] at hv
  have heq := mul_left_cancel₀ T.third.mass_pos.ne' hv
  simp_rw [inner_add_left,inner_sub_left,show ⟪center h,e⟫ - ⟪center f,e⟫ = c by linarith]
  exact hc

end CapillaryBS.PL
