import CapillaryBS.ExampleOnePieces
import CapillaryBS.ExampleOnePolar

/-! # The estimates for the enclosed and polar volumes -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.ExampleOne
open CapillaryBS.Dual CapillaryBS.Oblique CapillaryLp.Steiner
variable {n : ℕ} {θ b c t l H r : ℝ} {x y u : E (n+1)}

open CapillaryLp

theorem cylinder_volume (n : ℕ) (hl : l ≤ H) (hr : 0 ≤ r) :
    volume.real (cylinder n r l H) = ballVol n 1 * r^n * (H-l) := by
  rw [cylinder,measureReal_def,ambient_volume,Measure.volume_eq_prod,Measure.prod_prod,
    ENNReal.toReal_mul,← measureReal_def (μ:=volume) (s:=Icc l H),Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hl)]
  unfold ballVol disk
  rw [measureReal_def, Measure.addHaar_closedBall volume _ hr,
    Measure.addHaar_closedBall volume _ zero_le_one,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [mul_comm]

theorem volume_lower (n : ℕ) (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) :
    ballVol n 1 * (1+c/b^(n+1)) ≤ volume.real (body n c b) := by
  have hb' : 0 < b := by linarith
  refine le_trans ?_ (measureReal_mono (cylinder_subset hc hb) (body_compact n c b).measure_ne_top)
  rw [cylinder_volume n (low_le n hc hb) (inv_nonneg.mpr hb'.le),low,pow_succ,inv_pow]
  exact le_of_eq (by field_simp; ring)

theorem volume_upper (n : ℕ) (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) :
    volume.real (body n c b) ≤ ballVol n 1 * (1+1/b^(n+1)) := by
  have hb' : 0 < b := by linarith
  have hm : IsCompact (cylinder n b⁻¹ 0 (b^n+b⁻¹)) :=
    ((disk_compact _ _).prod isCompact_Icc).image (ambient n).continuous
  refine (measureReal_mono (outer_cylinder hc hb) hm.measure_ne_top).trans ?_
  rw [cylinder_volume n (by positivity) (inv_nonneg.mpr hb'.le),pow_succ,inv_pow]
  exact le_of_eq (by field_simp; ring)

theorem volume_limit (n : ℕ) (hc : c ∈ Ioo (-1) 0) :
    Tendsto (fun b => volume.real (body n c b)) atTop (𝓝 (ballVol n 1)) := by
  have hm (a : ℝ) : Tendsto (fun b => ballVol n 1 * (1+a/b^(n+1))) atTop (𝓝 (ballVol n 1)) := by
    have hh := (tendsto_const_nhds (x:=a)).div_atTop (tendsto_pow_atTop (Nat.succ_ne_zero n))
    simpa using ((hh.const_add 1).const_mul (ballVol n 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hm c) (hm 1)
    ((eventually_ge_atTop (1:ℝ)).mono fun _ hb => volume_lower n hc hb)
    ((eventually_ge_atTop (1:ℝ)).mono fun _ hb => volume_upper n hc hb)

theorem polar_limit (hn : 0 < n) (hc : c ∈ Ioo (-1) 0) :
    Tendsto (fun b => volume.real (Polar.body c (h (n:=n) c b))) atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop (1:ℝ)).mono fun _ hb => polar_lower n hc hb)
    ((tendsto_pow_atTop (Nat.succ_ne_zero n)).const_mul_atTop (coef_pos hn hc))

theorem product_limit (hn : 0 < n) (hc : c ∈ Ioo (-1) 0) :
    Tendsto (fun b => volume.real (body n c b) *
      volume.real (Polar.body c (h (n:=n) c b))) atTop atTop :=
  (volume_limit n hc).pos_mul_atTop (ballVol_pos n one_pos) (polar_limit hn hc)

end CapillaryBS.ExampleOne
