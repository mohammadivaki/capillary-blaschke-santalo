import CapillaryBS.LinearReflection

/-! # The volume of the reflected body -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

open Double

def mirrorIso (n : ℕ) : E (n+1) ≃ₗᵢ[ℝ] E (n+1) where
  toFun := Double.mirror
  invFun := Double.mirror
  left_inv q := by
    obtain ⟨p,rfl⟩ := (ambient n).surjective q
    simp
  right_inv q := by
    obtain ⟨p,rfl⟩ := (ambient n).surjective q
    simp
  map_add' q r := by
    obtain ⟨p,rfl⟩ := (ambient n).surjective q
    obtain ⟨s,rfl⟩ := (ambient n).surjective r
    rw [← map_add,Double.mirror_apply,Double.mirror_apply,Double.mirror_apply,← map_add]
    simp [add_comm]
  map_smul' t q := by
    obtain ⟨p,rfl⟩ := (ambient n).surjective q
    rw [← map_smul,Double.mirror_apply,Double.mirror_apply,← map_smul]
    simp
  norm_map' q := by
    change ‖Double.mirror q‖ = ‖q‖
    apply norm_eq
    intro i
    cases i using Fin.lastCases with
    | last => simp [mirror_last]
    | cast j => rw [mirror_castSucc]

theorem ground_null (n : ℕ) : volume {q : E (n+1) | z q = 0} = 0 := by
  let L : E (n+1) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (Fin.last n)).toLinearMap
  change volume (LinearMap.ker L : Set (E (n+1))) = 0
  apply Measure.addHaar_submodule
  intro h
  have he : z (axial n) = 0 := LinearMap.mem_ker.mp (show axial n ∈ LinearMap.ker L by simp [h])
  simp [z,axial] at he

theorem reflected_volume (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    volume.real (reflected (solid R u) : Set (E (n+1))) / 2 =
      volume.real (solid R u : Set (E (n+1))) := by
  let S := (solid R u : Set (E (n+1)))
  have hc : IsCompact S := (solid R u).isCompact
  have hc' : IsCompact (Double.mirror '' S) := hc.image (mirror_cont n)
  have he : volume (Double.mirror '' S) = volume S := by
    have h := (mirrorIso n).measurePreserving.measure_preimage hc'.measurableSet.nullMeasurableSet
    change volume ((mirrorIso n) ⁻¹' ((mirrorIso n) '' S)) = _ at h
    rw [Set.preimage_image_eq _ (mirrorIso n).injective] at h
    exact h.symm
  have hz {q : E (n+1)} (hq : q ∈ S) : 0 ≤ z q :=
    (solid_upper hn hR hu hq).trans_eq (height_last q)
  have hd : AEDisjoint volume S (Double.mirror '' S) := by
    apply measure_mono_null _ (ground_null n)
    rintro _ ⟨hq,p,hp,rfl⟩
    refine le_antisymm ?_ (hz hq)
    rw [z,mirror_last]
    exact neg_nonpos.mpr (hz hp)
  rw [coe_reflected hn hR hu, unionSet,measureReal_union₀ hc'.measurableSet.nullMeasurableSet
    hd hc.measure_ne_top hc'.measure_ne_top,measureReal_def,measureReal_def,he]
  change ((volume S).toReal + (volume S).toReal) / 2 = (volume S).toReal
  ring

theorem model_eq_unitCap (hn : 0 < n) (hθ : Acute θ) :
    (solid (Real.tan θ) (model (n:=n) (Real.tan θ)) : Set (E (n+1))) =
      unitCap (n:=n) (Real.cos θ) := by
  rw [model_solid hθ hn, upperHalf_standard, vertical_last]
  rfl

end CapillaryBS.Linear
