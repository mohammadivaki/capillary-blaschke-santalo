import CapillaryBS.PLProjection
import CapillaryBS.PLTails

/-! # The translation in the equality case on p. 9

Apply Prékopa–Leindler to parallel cuts of equal mass. The quantile
calculation yields a translation in each projection. After centering, the two densities agree
by uniqueness of the characteristic function.
-/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology
namespace CapillaryBS.PL
set_option maxHeartbeats 1300000

variable {d : ℕ} {f g h : E d → ℝ}

private theorem map_add (f : E d → ℝ) (w : E d) :
    (ρ f).map (fun x => x+w) = ρ (fun y => f (y-w)) := by
  ext S hS
  have ht : Measurable (fun x : E d => x+w) := by fun_prop
  rw [Measure.map_apply ht hS,ρ,ρ,withDensity_apply _ (hS.preimage ht),
    withDensity_apply _ hS,← lintegral_indicator (hS.preimage ht),← lintegral_indicator hS,
    ← lintegral_add_right_eq_self (S.indicator (fun y => ENNReal.ofReal (f (y-w)))) w]
  apply lintegral_congr
  intro x
  by_cases hx : x+w ∈ S
  · rw [indicator_of_mem (show x ∈ (fun x => x+w) ⁻¹' S from hx),
      indicator_of_mem hx,add_sub_cancel_right]
  · rw [indicator_of_notMem (show x ∉ (fun x => x+w) ⁻¹' S from hx),indicator_of_notMem hx]

private theorem Triple.translate (T : Triple f g h)
    (mf : Integrable (fun x => ‖x‖ * f x)) (mh : Integrable (fun x => ‖x‖ * h x)) :
    ∃ w, ∀ x, f x = h (x + w) := by
  let w := center h - center f
  let := T.first.finite
  let := T.third.finite
  have he : (ρ f).map (fun x => x+w) = ρ h := by
    apply Measure.ext_of_charFun
    funext e
    by_cases hz : e = 0
    · rw [hz,charFun_zero,charFun_zero,measureReal_def,Measure.map_apply (by fun_prop)
        MeasurableSet.univ,preimage_univ,← measureReal_def,T.first.total,T.left,T.third.total]
    rw [charFun_map_eq_charFun_map_inner_one (by fun_prop),
      T.center_projection hz mf mh]
    simpa only [Measure.map_id'] using
      (charFun_map_eq_charFun_map_inner_one (μ := ρ h) (Y := fun x => x) (by fun_prop) e).symm
  rw [map_add,ρ,ρ] at he
  have hf : Continuous (fun x => f (x-w)) :=
    T.first.cont.comp (continuous_id.sub continuous_const)
  have he' := (withDensity_eq_iff_of_sigmaFinite
    hf.measurable.ennreal_ofReal.aemeasurable
    T.third.cont.measurable.ennreal_ofReal.aemeasurable).mp he
  have eq : (fun x => f (x-w)) = h := by
    apply (hf.ae_eq_iff_eq volume T.third.cont).mp
    filter_upwards [he'] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (T.first.pos _).le (T.third.pos _).le).mp hx
  refine ⟨w, fun x => ?_⟩
  simpa only [add_sub_cancel_right] using congrFun eq (x+w)

private theorem Density.scale (F : Density f) {a : ℝ} (ha : 0 < a) :
    Density (fun x => a * f x) :=
  ⟨continuous_const.mul F.cont,fun x => mul_pos ha (F.pos x),F.int.const_mul a⟩

/-- Dubuc's translation conclusion at the midpoint. The positive continuous
densities used here have full support and the indicated finite first moments. -/
theorem equality (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x) (ph : ∀ x, 0 < h x)
    (if' : Integrable f) (ig : Integrable g) (ih : Integrable h)
    (point : ∀ x y, f x * g y ≤ h ((2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • y) ^ 2)
    (mf : Integrable (fun x => ‖x‖ * f x)) (mh : Integrable (fun x => ‖x‖ * h x))
    (he : (∫ x, f x) * (∫ x, g x) = (∫ x, h x)^2) :
    ∃ (a : ℝ) (w : E d), 0 < a ∧ ∀ x, f x = a * h (x + w) := by
  have F : Density f := ⟨hf,pf,if'⟩
  have G : Density g := ⟨hg,pg,ig⟩
  have H : Density h := ⟨hh,ph,ih⟩
  let a := (∫ x, h x) / (∫ x, f x)
  let b := (∫ x, h x) / (∫ x, g x)
  have ha := div_pos H.mass_pos F.mass_pos
  have hb := div_pos H.mass_pos G.mass_pos
  have hab : a*b = 1 := by
    rw [show a*b = _ from div_mul_div_comm _ _ _ _, he, ← sq,div_self (sq_pos_of_pos H.mass_pos).ne']
  have T : Triple (fun x => a * f x) (fun x => b * g x) h := by
    refine ⟨F.scale ha,G.scale hb,H,?_,?_,?_⟩
    · rw [integral_const_mul,div_mul_cancel₀ _ F.mass_pos.ne']
    · rw [integral_const_mul,div_mul_cancel₀ _ G.mass_pos.ne']
    · intro x y
      rw [mul_mul_mul_comm,hab,one_mul]
      exact point x y
  have mf' : Integrable (fun x => ‖x‖ * (a * f x)) := by
    simp_rw [mul_left_comm _ a]
    exact mf.const_mul a
  obtain ⟨w,hw⟩ := T.translate mf' mh
  refine ⟨a⁻¹,w,inv_pos.mpr ha,fun x => ?_⟩
  rw [← hw x,inv_mul_cancel_left₀ ha.ne']

end CapillaryBS.PL
