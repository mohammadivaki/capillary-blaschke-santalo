import CapillaryBS.DualAngularImage

/-! # The inverse gradients in Lemma 2.3

We use the angular construction to determine the image and the preimage on the open
orthant. By the Legendre identities, this inverse agrees with F on
the sector. On the vertical ray the inverse formulas are valid directly.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

theorem translated_norm (hc : 0 < c) (h1 : c < 1) (hx : 0 < z x) :
    ‖x + (c * gaugeC c x) • axial n‖ = gaugeC c x := by
  have hp := gauge_pos hc h1 (norm_pos_z hx)
  have he := gauge_relation hc h1 hx
  have hr : root c x = (1-c^2)*gaugeC c x - c*z x := by linarith only [he]
  have h := root_sq hc h1 x
  rw [hr] at h
  apply (sq_eq_sq₀ (norm_nonneg _) hp.le).mp
  rw [norm_add_sq_real,real_inner_smul_right,inner_ax,norm_ax_sq]
  apply mul_left_cancel₀ (sin_sq_pos hc h1).ne'
  linear_combination -h

theorem norm_DV (hc : 0 < c) (h1 : c < 1) (hx : 0 < z x) :
    ‖DV c x‖ = gaugeC c x / root c x * gaugeC c x := by
  have h := norm_pos_z hx
  rw [DV,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (gauge_pos hc h1 h) (root_pos hc h1 h)),
    translated_norm hc h1 hx]

theorem DV_upper (hc : 0 < c) (h1 : c < 1) (hx : 0 < z x) :
    c * ‖DV c x‖ < z (DV c x) := by
  have h := norm_pos_z hx
  have hm := div_pos (gauge_pos hc h1 h) (root_pos hc h1 h)
  rw [norm_DV hc h1 hx,z_DV,mul_left_comm]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ hx) hm

theorem ratio_DV (hc : 0 < c) (h1 : c < 1) (hx : 0 < z x) :
    ratio c (DV c x) = root c x / gaugeC c x := by
  have h := norm_pos_z hx
  have hg := gauge_pos hc h1 h
  have hr := root_pos hc h1 h
  rw [ratio,norm_DV hc h1 hx,z_DV]
  field_simp
  linear_combination gauge_relation hc h1 hx

theorem F_DV (hc : 0 < c) (h1 : c < 1) (hx : 0 < z x) : F c (DV c x) = x := by
  have h := norm_pos_z hx
  rw [F,ratio_DV hc h1 hx,norm_DV hc h1 hx, DV,smul_add,smul_smul,mul_left_comm c,
    add_sub_cancel_right,smul_smul,div_mul_div_cancel₀ (gauge_pos hc h1 h).ne',
    div_self (root_pos hc h1 h).ne',one_smul]

theorem root_F (hc : 0 < c) (h1 : c < 1) (h : c*‖y‖ < z y) :
    root c (F c y) = ratio c y * (‖y‖ - c*z y) := by
  have hy := norm_pos_z (sector_upper hc h)
  have hr := ratio_pos hc h1 hy
  have hs : ratio c y * ‖y‖ = ‖y‖ - c*z y := by
    rw [ratio,sub_mul,one_mul,div_mul_cancel₀ _ hy.ne']
  have ht : 0 < ‖y‖ - c*z y := hs ▸ mul_pos hr hy
  apply (sq_eq_sq₀ (root_pos hc h1 (norm_pos_z (F_upper hc h1 h))).le (mul_pos hr ht).le).mp
  rw [root_sq hc h1,z_F]
  rw [F,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,norm_sub_sq_real,
    real_inner_smul_right,inner_ax,norm_ax_sq]
  ring

theorem gauge_F (hc : 0 < c) (h1 : c < 1) (h : c*‖y‖ < z y) :
    gaugeC c (F c y) = ratio c y * ‖y‖ := by
  apply mul_left_cancel₀ (sin_sq_pos hc h1).ne'
  rw [gauge_relation hc h1 (F_upper hc h1 h),root_F hc h1 h,z_F]
  ring

theorem DV_F (hc : 0 < c) (h1 : c < 1) (h : c*‖y‖ < z y) :
    DV c (F c y) = y := by
  have hy := norm_pos_z (sector_upper hc h)
  have hr := ratio_pos hc h1 hy
  have hs : ratio c y * ‖y‖ = ‖y‖ - c*z y := by
    rw [ratio,sub_mul,one_mul,div_mul_cancel₀ _ hy.ne']
  rw [DV,gauge_F hc h1 h,root_F hc h1 h,← hs,
    mul_div_mul_left _ _ hr.ne',mul_left_comm c,F,smul_sub,smul_smul,sub_add_cancel,
    smul_smul]
  rw [show ‖y‖ / (ratio c y * ‖y‖) * ratio c y = 1 by field_simp,one_smul]

theorem maps_DV (hc : 0 < c) (h1 : c < 1) : MapsTo (DV c) (pos (n+1)) (sector c) := by
  intro x hx
  have hz : 0 < z x := hx _
  have hn := norm_pos_z hz
  have hg := gauge_pos hc h1 hn
  have hsector : c*‖DV c x‖ < z (DV c x) := by
    rcases Nat.eq_zero_or_pos n with hn|hn
    · exact DV_upper hc h1 hz
    · exact Angles.image_upper hc h1 hn hx
  refine ⟨fun i => ?_,hsector⟩
  change 0 < gaugeC c x / root c x * (x i + c*gaugeC c x * axial n i)
  apply mul_pos (div_pos hg (root_pos hc h1 hn))
  apply add_pos_of_pos_of_nonneg (hx i)
  apply mul_nonneg (mul_pos hc hg).le
  simp [axial,EuclideanSpace.single,PiLp.single_apply]
  split <;> simp

theorem maps_F (hc : 0 < c) (h1 : c < 1) : MapsTo (F c) (sector c) (pos (n+1)) := by
  intro y hy i
  by_cases hi : i = Fin.last n
  · subst i
    exact F_upper hc h1 hy.2
  have he : axial n i = 0 := by simp [axial,EuclideanSpace.single,hi]
  change 0 < ratio c y * (y i - c*‖y‖ * axial n i)
  rw [he,mul_zero,sub_zero]
  exact mul_pos (ratio_pos hc h1 (norm_pos_z (sector_upper hc hy.2))) (hy.1 i)

theorem surjOn_DV (hc : 0 < c) (h1 : c < 1) :
    SurjOn (DV c) (pos (n+1)) (sector c) := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · exact fun y hy => ⟨F c y,maps_F hc h1 hy,DV_F hc h1 hy.2⟩
  · exact Angles.onto hc h1 hn

/-- The preimage constructed from the slope on p. 7 is the gradient of
the Legendre transform. -/
theorem DV_F_sector (hc : 0 < c) (h1 : c < 1) (hy : y ∈ sector c) :
    DV c (F c y) = y := by
  obtain ⟨x,hx,rfl⟩ := surjOn_DV hc h1 hy
  rw [F_DV hc h1 (show 0 < z x from hx _)]

theorem bijOn_F (hc : 0 < c) (h1 : c < 1) :
    BijOn (F c) (sector c) (pos (n+1)) := by
  refine ⟨maps_F hc h1,?_,fun x hx => ⟨DV c x,maps_DV hc h1 hx,F_DV hc h1 (hx _)⟩⟩
  intro a ha b hb he
  rw [← DV_F_sector hc h1 ha,he,DV_F_sector hc h1 hb]

end CapillaryBS.Dual
