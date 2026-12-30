import CapillaryBS.Mass
import CapillaryBS.Substitution

/-! # The angular integral of the dual potential -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryLp.Steiner CapillaryBS.Dual
variable {K : ConvexBody (E (n+1))}

def wedge (c : ℝ) : E (n+1) → ℝ := (upper c).indicator (jac c)

theorem wedge_smul (c : ℝ) (t : ℝ) (ht : 0 < t) (u : E (n+1)) :
    wedge c (t • u) = wedge c u := by
  unfold wedge
  by_cases hu : u ∈ upper c
  · rw [indicator_of_mem hu,indicator_of_mem ((upper_scale c ht u).mpr hu),jac_scale c ht]
  · rw [indicator_of_notMem hu,indicator_of_notMem (mt (upper_scale c ht u).mp hu)]

theorem wedge_integral (hc : 0 < c) (h1 : c < 1)
    (h0 : (0:E (n+1)) ∈ interior (K:Set _)) :
    (∫ y, wedge c y * exp (-dualPotential K y)) =
      radialConstant n * (capIntegral c K.innerSupportFun * (n+1:ℝ)) := by
  have H := gaussian (support_cont h0) (fun u hu => support_pos h0 (sphere_ne hu))
    (fun t ht u => K.innerSupportFun_smul_of_nonneg u ht.le)
    ((jac_meas n c).indicator (upper_meas c n))
    (fun x => indicator_nonneg (fun y _ => jac_nn hc h1 y) x) (wedge_smul c)
  rw [← angular_upper hc h1,← integral_indicator (upper_meas c n)]
  unfold wedge dualPotential
  refine H.trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  by_cases h : u ∈ upper c <;> simp [h]

def horizontal (n : ℕ) := Finset.univ.erase (Fin.last n)

theorem wedge_refl {i : Fin (n+1)} (hi : i ∈ horizontal n) (x : E (n+1)) :
    wedge c (refl i x) = wedge c x := by
  have hz : z (refl i x) = z x := by
    rw [z,refl_apply,ite_eq_right (Finset.mem_erase.mp hi).1.symm]; rfl
  have hn := norm_abs_eq (refl_abs i x)
  have hu : refl i x ∈ upper c ↔ x ∈ upper c := by simp [upper,hn,hz]
  unfold wedge
  by_cases hx : x ∈ upper c
  · rw [indicator_of_mem hx,indicator_of_mem (hu.mpr hx),jac,jac,hz,hn]
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt hu.mp hx)]

theorem quadrant_upper (hc : 0 < c) :
    upper (n:=n) c ∩ quadrant (horizontal n) = sector c := by
  ext x
  constructor
  · rintro ⟨hu,hq⟩
    refine ⟨fun i => ?_,hu⟩
    by_cases hi : i = Fin.last n
    · subst i
      exact sector_upper hc hu
    exact hq i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
  · rintro ⟨hp,hu⟩
    exact ⟨hu,fun i _ => hp i⟩

theorem mass_dual (hc : 0 < c) (h1 : c < 1)
    (h0 : (0:E (n+1)) ∈ interior (K:Set _)) (hs : Unconditional K) :
    mass (dualPotential K ∘ DV c) = factor n * capIntegral c K.innerSupportFun := by
  have mw : Measurable (@wedge n c) := (jac_meas n c).indicator (upper_meas c n)
  have hn : ∀ x : E (n+1), 0 ≤ wedge c x :=
    indicator_nonneg (fun x _ => jac_nn hc h1 x)
  have md : Measurable (dualPotential K) :=
    (((support_cont h0).pow 2).div_const _).measurable
  have H := split_real (f:=fun y => wedge c y * exp (-dualPotential K y)) (mw.mul md.neg.exp) (fun x => mul_nonneg (hn _) (exp_pos _).le)
    (horizontal n) (by
      intro i hi x
      simp only [wedge_refl hi,dualPotential,hs _ _ (refl_abs i x)])
  have he : ∀ x : E (n+1), wedge c x * exp (-dualPotential K x) =
      (upper c).indicator (fun y => jac c y * exp (-dualPotential K y)) x := by
    intro x
    by_cases h : x ∈ upper c <;> simp [wedge,h]
  rw [wedge_integral hc h1 h0,show (horizontal n).card = n by
    simp [horizontal,Finset.card_erase_of_mem]] at H
  simp_rw [he] at H
  rw [setIntegral_indicator (upper_meas c n),inter_comm,quadrant_upper hc] at H
  unfold mass
  simp only [Function.comp_apply]
  rw [gradient_substitution hc h1 (fun y => exp (-dualPotential K y)),factor]
  apply mul_left_cancel₀ (show (2:ℝ)^n ≠ 0 by positivity)
  rw [← H]
  field_simp

end CapillaryBS
