import CapillaryBS.Lens

/-! # The standard support function and the volume of C -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryBS.Dual

theorem admissible_scale {t : ℝ} (ht : 0 < t) (x : E (n+1)) :
    admissible c 1 (t⁻¹ • x) ↔ admissible c t x := by
  rw [admissible,admissible,norm_smul,z_smul,abs_mul,Real.norm_of_nonneg (by positivity),
    abs_of_pos (inv_pos.mpr ht)]
  field_simp

theorem equation_21 (hc : 0 < c) (h1 : c < 1) (x : E (n+1)) :
    gauge (lens n hc h1 : Set (E (n+1))) x = gaugeC c x := by
  by_cases hx : x = 0
  · simp [hx,gaugeC,root,z_zero]
  have H (t : ℝ) (ht : 0 < t) : gauge (lens n hc h1 : Set (E (n+1))) x ≤ t ↔ gaugeC c x ≤ t := by
    rw [ConvexBody.gauge_le_iff_mem_smul (lens_center n hc h1) ht,
      mem_smul_set_iff_inv_smul_mem₀ ht.ne',gauge_le hc h1 x ht,← admissible_scale ht x]
    exact lens_mem hc h1 _
  exact le_antisymm ((H _ (Dual.gauge_pos hc h1 (norm_pos_iff.mpr hx))).mpr le_rfl)
    ((H _ (body_gauge_pos (lens_center n hc h1) hx)).mp le_rfl)


theorem potential_model (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    potential (lens n hc h1) = V c := by
  ext x
  rw [potential,equation_21,V]

theorem support_lens (hc : 0 < c) (h1 : c < 1) (y : E (n+1)) :
    (lens n hc h1).innerSupportFun y = height c y := by
  have H := (legendre (lens_center n hc h1) y).csSup_eq
  rw [potential_model,legendre_V hc h1,height_sq hc h1,dualPotential] at H
  have hp : 0 ≤ (lens n hc h1).innerSupportFun y := by
    simpa using ConvexBody.inner_le_innerSupportFun y (interior_subset (lens_center n hc h1))
  exact (sq_eq_sq₀ hp (height_nonneg hc h1 _)).mp (by linarith)

theorem lens_volume (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    volume.real (lens n hc h1 : Set (E (n+1))) = 2 * volume.real (unitCap (n:=n) c) := by
  let S := (lens n hc h1 : Set (E (n+1)))
  have hm : MeasurableSet S := (lens n hc h1).isCompact.measurableSet
  have he : ∀ x, S.indicator (fun _ => (1:ℝ≥0∞)) (refl (Fin.last n) x) =
      S.indicator (fun _ => 1) x := by
    intro x
    have hu := (lens_unconditional n hc h1).invariant
    by_cases h : x ∈ S
    · exact (indicator_of_mem (hu _ h _ (fun j => (refl_abs _ _ j).symm)) _).trans
        (indicator_of_mem h (fun _ => (1:ℝ≥0∞))).symm
    · have h' : refl (Fin.last n) x ∉ S := fun hy => h (hu _ hy _ (refl_abs _ _))
      rw [indicator_of_notMem h,indicator_of_notMem h']
  have H := split_coord (measurable_const.indicator hm) he
  rw [lintegral_indicator hm,setLIntegral_one,setLIntegral_indicator hm,setLIntegral_one] at H
  have hS : S ∩ {x : E (n+1) | 0 < x (Fin.last n)} =ᵐ[volume] unitCap c := by
    rw [← lens_upper n hc h1]
    filter_upwards [ae_coord (Fin.last n)] with x hx
    exact and_congr_right (fun _ => lt_iff_le_and_ne.trans (and_iff_left hx.symm))
  rw [measure_congr hS] at H
  rw [Measure.real,Measure.real,H,ENNReal.toReal_mul,ENNReal.toReal_ofNat]

theorem mass_model (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    mass (V (n:=n) c) = factor n * volume.real (unitCap (n:=n) c) := by
  rw [← potential_model n hc h1,mass_gauge (lens_center n hc h1)
    (lens_unconditional n hc h1),lens_volume]
  ring

end CapillaryBS
