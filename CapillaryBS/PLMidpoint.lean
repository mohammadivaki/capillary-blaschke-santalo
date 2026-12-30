import CapillaryBS.Basic
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-! # Prékopa–Leindler on measurable cuts, pp. 7–8 -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology
namespace CapillaryBS.PL
set_option maxHeartbeats 1300000

variable {d : ℕ} {f g h : E d → ℝ}

private theorem root_ineq {a b c : ℝ≥0∞} :
    a ^ (1-(2:ℝ)⁻¹) * b ^ ((2:ℝ)⁻¹) ≤ c ↔ a*b ≤ c ^ 2 := by
  rw [show (1-(2:ℝ)⁻¹) = (2:ℝ)⁻¹ by norm_num,
    ← ENNReal.mul_rpow_of_nonneg a b (by norm_num : (0:ℝ) ≤ 2⁻¹),
    ← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2), ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_two]

theorem midpoint (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x) (ph : ∀ x, 0 ≤ h x)
    (if' : Integrable f) (ig : Integrable g) (ih : Integrable h)
    (point : ∀ x y, f x * g y ≤ h ((2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • y) ^ 2) :
    (∫ x, f x) * (∫ x, g x) ≤ (∫ x, h x)^2 := by
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [ENNReal.ofReal_mul (integral_nonneg pf), ENNReal.ofReal_pow (integral_nonneg ph),
    ofReal_integral_eq_lintegral_ofReal if' (Eventually.of_forall pf),
    ofReal_integral_eq_lintegral_ofReal ig (Eventually.of_forall pg),
    ofReal_integral_eq_lintegral_ofReal ih (Eventually.of_forall ph), ← root_ineq]
  apply TauCeti.hasPrekopaLeindler_volume (E d) (by norm_num) (by norm_num)
    hf.ennreal_ofReal hg.ennreal_ofReal hh.ennreal_ofReal
  intro x y
  rw [root_ineq,show 1-(2:ℝ)⁻¹ = (2:ℝ)⁻¹ by norm_num,
    ← ENNReal.ofReal_mul (pf _), ← ENNReal.ofReal_pow (ph _)]
  exact ENNReal.ofReal_le_ofReal (point x y)

/-- The midpoint Prékopa–Leindler inequality as used in (2.3). -/
theorem inequality (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x) (ph : ∀ x, 0 < h x)
    (if' : Integrable f) (ig : Integrable g) (ih : Integrable h)
    (point : ∀ x y, f x * g y ≤ h ((2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • y) ^ 2) :
    (∫ x, f x) * (∫ x, g x) ≤ (∫ x, h x)^2 :=
  midpoint hf.measurable hg.measurable hh.measurable
    (fun x => (pf x).le) (fun x => (pg x).le) (fun x => (ph x).le) if' ig ih point

structure Density (f : E d → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x, 0 < f x
  int : Integrable f

theorem Density.mass_pos (F : Density f) : 0 < ∫ x, f x :=
  integral_pos_of_integrable_nonneg_ne_zero F.cont F.int
    (fun x => (F.pos x).le) (F.pos 0).ne'

structure Triple (f g h : E d → ℝ) : Prop where
  first : Density f
  second : Density g
  third : Density h
  left : (∫ x, f x) = ∫ x, h x
  right : (∫ x, g x) = ∫ x, h x
  point : ∀ x y, f x * g y ≤ h ((2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • y) ^ 2

theorem Triple.cut (T : Triple f g h) {A B C : Set (E d)} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hc : MeasurableSet C)
    (incl : ∀ x ∈ A, ∀ y ∈ B, (2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • y ∈ C) :
    (∫ x in A, f x) * (∫ x in B, g x) ≤ (∫ x in C, h x)^2 := by
  rw [← integral_indicator ha, ← integral_indicator hb, ← integral_indicator hc]
  apply midpoint (T.first.cont.measurable.indicator ha) (T.second.cont.measurable.indicator hb)
    (T.third.cont.measurable.indicator hc)
    (indicator_nonneg fun x _ => (T.first.pos x).le)
    (indicator_nonneg fun x _ => (T.second.pos x).le)
    (indicator_nonneg fun x _ => (T.third.pos x).le)
    (T.first.int.indicator ha) (T.second.int.indicator hb) (T.third.int.indicator hc)
  intro x y
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · rw [indicator_of_mem hx,indicator_of_mem hy,indicator_of_mem (incl x hx y hy)]
      exact T.point x y
    · rw [indicator_of_notMem hy,mul_zero]
      exact sq_nonneg _
  · rw [indicator_of_notMem hx,zero_mul]
    exact sq_nonneg _

end CapillaryBS.PL
