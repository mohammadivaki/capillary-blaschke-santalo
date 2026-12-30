import CapillaryBS.PolarLevel
import CapillaryBS.DualLegendre

/-! # The capillary polar body in radial coordinates

Writing u for a unit normal, the corresponding capillary direction
is u - c • axial n. The radial bound is the reciprocal of the
capillary support function.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology CapillaryLp.Steiner CapillaryBS.Dual
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS.Polar
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

variable {h : E (n+1) → ℝ} {u : E (n+1)} {r : ℝ}

def radius (c : ℝ) (h : E (n+1) → ℝ) (u : E (n+1)) := (1-c*z u) / h u

def body (c : ℝ) (h : E (n+1) → ℝ) : Set (E (n+1)) :=
  {x | ∃ u : E (n+1), ‖u‖ = 1 ∧ c ≤ z u ∧
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ radius c h u ∧ x = r • (u-c • axial n)}

def radialDomain (c : ℝ) (h : E (n+1) → ℝ) : Set (E (n+1)) :=
  {y | 0 < ‖y‖ ∧ c ≤ z (unit y) ∧ ‖y‖ ≤ radius c h (unit y)}

theorem ratio_pos_abs (hc : |c| < 1) (hx : 0 < ‖x‖) : 0 < ratio c x := by
  apply sub_pos.mpr
  rw [div_lt_iff₀ hx,one_mul]
  have he : c*z x ≤ |c| * |z x| := by rw [← abs_mul]; exact le_abs_self _
  exact (he.trans (mul_le_mul_of_nonneg_left (z_abs x) (abs_nonneg _))).trans_lt
    (mul_lt_of_lt_one_left hx hc)

theorem weight_pos_abs (hc : |c| < 1) (hu : ‖u‖ = 1) : 0 < 1-c*z u := by
  have hh := ratio_pos_abs (x := u) hc (by rw [hu]; norm_num)
  rwa [ratio,hu,div_one] at hh

theorem weight_pos (hc : 0 < c) (h1 : c < 1) (hu : ‖u‖ = 1) : 0 < 1-c*z u := by
  have hh := ratio_pos (y := u) hc h1 (by rw [hu]; norm_num)
  rwa [ratio,hu,div_one] at hh

theorem radius_pos_abs (hc : |c| < 1) (hu : ‖u‖ = 1) (hp : 0 < h u) :
    0 < radius c h u :=
  div_pos (weight_pos_abs hc hu) hp

theorem measurable_radius (c : ℝ) (hh : Measurable h) : Measurable (radius c h) :=
  (measurable_const.sub (measurable_const.mul (z_cont n).measurable)).div hh

theorem measurable_radialDomain (c : ℝ) (hh : Measurable h) :
    MeasurableSet (radialDomain c h) :=
  (measurableSet_lt (measurable_const (a:=(0:ℝ))) measurable_norm).inter
    ((measurableSet_le (measurable_const (a:=c)) ((z_cont n).measurable.comp unit_meas)).inter
      (measurableSet_le measurable_norm ((measurable_radius c hh).comp unit_meas)))

theorem radialDomain_smul (c : ℝ) (h : E (n+1) → ℝ) (hu : ‖u‖ = 1) (hr : 0 < r) :
    r • u ∈ radialDomain c h ↔ c ≤ z u ∧ r ≤ radius c h u := by
  change 0 < ‖r • u‖ ∧ c ≤ z (unit (r • u)) ∧ ‖r • u‖ ≤ radius c h (unit (r • u)) ↔ _
  rw [norm_smul,Real.norm_of_nonneg hr.le,hu,mul_one,unit_smul hr hu,and_iff_right hr]

theorem shift_ray (c : ℝ) (hu : ‖u‖ = 1) (hr : 0 ≤ r) :
    shift c (r • u) = r • (u-c • axial n) := by
  rw [shift,norm_smul,Real.norm_of_nonneg hr,hu,mul_one,smul_sub,smul_smul,mul_comm]

theorem shift_injective (hc : |c| < 1) :
    Function.Injective (shift (n:=n) c) := by
  intro x y he
  have hd : x-y = (c*(‖x‖-‖y‖)) • axial n := by
    rw [mul_sub,sub_smul]
    unfold shift at he
    exact sub_eq_zero.mp (by rw [sub_sub_sub_comm,he,sub_self])
  have hh : ‖x-y‖ = |c| * |‖x‖-‖y‖| := by
    rw [hd,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,abs_mul]
  by_contra hne
  linarith only [hh,mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (abs_nonneg c),
    mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hc]

theorem volume_body_image (c : ℝ) (h : E (n+1) → ℝ) :
    volume (body c h) = volume (shift c '' radialDomain c h) := by
  apply le_antisymm
  · have hs : body c h ⊆ shift c '' radialDomain c h ∪ {0} := by
      rintro _ ⟨u,hu,hz,r,hr,hb,rfl⟩
      rcases hr.eq_or_lt with he|hr
      · right
        rw [← he,zero_smul]
        rfl
      exact Or.inl ⟨r • u,(radialDomain_smul c h hu hr).mpr ⟨hz,hb⟩,shift_ray c hu hr.le⟩
    apply le_trans (measure_mono hs)
    apply le_trans (measure_union_le _ _)
    rw [measure_singleton,add_zero]
  · apply measure_mono
    rintro _ ⟨y,⟨hy,hz,hb⟩,rfl⟩
    have hu := norm_unit (norm_pos_iff.mp hy)
    exact ⟨unit y,hu,hz,‖y‖,hy.le,hb,by
      rw [← shift_ray c hu hy.le,norm_smul_unit]⟩

end CapillaryBS.Polar
