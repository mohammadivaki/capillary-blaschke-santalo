import CapillaryBS.DualRegular
import CapillaryBS.DualStrict

/-! # The two Hessians and the inverse identities on the open orthant -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

def beltL (c : ℝ) (n : ℕ) : E (n+1) →L[ℝ] E (n+1) :=
  (1-c^2) • (ContinuousLinearMap.id ℝ _ - (coord n).smulRight (axial n))

theorem det_belt (c : ℝ) (n : ℕ) : (beltL c n).det = 0 := by
  have he : (beltL c n).toLinearMap = (1-c^2) •
      LinearMap.transvection (-(coord n).toLinearMap) (axial n) := by
    ext1 v
    simp [beltL, LinearMap.transvection.apply, sub_eq_add_neg]
  rw [ContinuousLinearMap.det,he,LinearMap.det_smul,LinearMap.transvection.det]
  simp [coord_apply,axis_z]

theorem det_G_belt (hy : |z y| < c*‖y‖) : (fderiv ℝ (G c) y).det = 0 := by
  have he : G c =ᶠ[𝓝 y] beltL c n := by
    filter_upwards [(isOpen_lt (z_cont n).abs (continuous_const.mul continuous_norm)).mem_nhds hy]
      with x hx using G_belt (le_of_lt hx)
  rw [((beltL c n).hasFDerivAt.congr_of_eventuallyEq he).fderiv,det_belt]

theorem eq_upper (hy : c*‖y‖ < z y) : G c =ᶠ[𝓝 y] F c := by
  filter_upwards [(isOpen_lt (continuous_const.mul continuous_norm) (z_cont n)).mem_nhds hy]
    with x hx using G_upper hx

theorem upper_derivative (hc : 0 < c) (hy : c*‖y‖ < z y) :
    HasFDerivAt (G c) (fderiv ℝ (F c) y) y :=
  ((smooth_F c (norm_pos_z (sector_upper hc hy))).differentiableAt
    (by simp)).hasFDerivAt.congr_of_eventuallyEq (eq_upper hy)

theorem lower_derivative (hc : 0 < c) (hy : c*‖y‖ < -z y) :
    HasFDerivAt (G c) (fderiv ℝ (F c) (-y)) y := by
  have hh : c*‖-y‖ < z (-y) := by rw [norm_neg,z_neg]; exact hy
  have he : G c =ᶠ[𝓝 y] (fun v => -F c (-v)) := by
    filter_upwards [(isOpen_lt (continuous_const.mul continuous_norm) (z_cont n).neg).mem_nhds hy]
      with x hx using G_lower hc hx
  have hd := ((smooth_F c (norm_pos_z (sector_upper hc hh))).differentiableAt
    (by simp)).hasFDerivAt
  apply HasFDerivAt.congr_of_eventuallyEq _ he
  apply (hd.comp y (hasFDerivAt_id (𝕜 := ℝ) y).neg).neg.congr_fderiv
  ext1 v
  simp

def caps (c : ℝ) : Set (E (n+1)) := {y | c*‖y‖ < |z y|}

theorem open_caps (n : ℕ) (c : ℝ) : IsOpen (caps (n:=n) c) :=
  isOpen_lt (continuous_const.mul continuous_norm) (z_cont n).abs

theorem caps_derivative (hc : 0 < c) (hy : y ∈ caps c) :
    HasFDerivAt (G c) (fderiv ℝ (G c) y) y := by
  change c*‖y‖ < |z y| at hy
  rcases lt_abs.mp hy with hi|hi
  · exact (upper_derivative hc hi).differentiableAt.hasFDerivAt
  · exact (lower_derivative hc (show c*‖y‖ < -z y by linarith)).differentiableAt.hasFDerivAt

theorem det_G_caps (hc : 0 < c) (h1 : c < 1) (hy : y ∈ caps c) :
    (fderiv ℝ (G c) y).det = (1-c*|z y|/‖y‖)^(n+2) := by
  change c*‖y‖ < |z y| at hy
  rcases lt_abs.mp hy with hi|hi
  · have hh := sector_upper hc hi
    rw [(upper_derivative hc hi).fderiv,det_F hc h1 (norm_pos_z hh),abs_of_pos hh]
    rfl
  · have hh : c*‖-y‖ < z (-y) := by rw [norm_neg,z_neg]; linarith
    have hz := sector_upper hc hh
    rw [(lower_derivative hc (show c*‖y‖ < -z y by linarith)).fderiv,
      det_F hc h1 (norm_pos_z hz),jac,z_neg,norm_neg]
    rw [z_neg] at hz
    rw [abs_of_neg (neg_pos.mp hz)]

/-- Lemma 2.3. The inverse diffeomorphisms are the two gradients. -/
theorem lemma_2_3 (hc : 0 < c) (h1 : c < 1) :
    BijOn (gradient (V c)) (pos (n+1)) (sector c) ∧
    ContDiffOn ℝ ∞ (gradient (V c)) (pos (n+1)) ∧
    ContDiffOn ℝ ∞ (gradient (Vstar (n:=n) c)) (sector c) ∧
    LeftInvOn (gradient (Vstar c)) (gradient (V c)) (pos (n+1)) ∧
    RightInvOn (gradient (Vstar c)) (gradient (V c)) (sector (n:=n) c) ∧
    ∀ x ∈ pos (n+1), (fderiv ℝ (gradient (V c)) x).det *
      (fderiv ℝ (gradient (Vstar c)) (gradient (V c) x)).det = 1 := by
  simp only [gradient_Vstar hc h1]
  have he : EqOn (gradient (V c)) (DV c) (pos (n+1)) :=
    fun _ hx => (DV_grad hc h1 hx).gradient
  refine ⟨(bijOn_DV hc h1).congr he.symm,(contDiffOn_DV hc h1).congr he,
    (inverse_smooth hc h1).congr (fun _ hy => G_upper hy.2),?_,?_,?_⟩
  · intro x hx
    rw [he hx,G_upper (maps_DV hc h1 hx).2,F_DV hc h1 (hx _)]
  · intro y hy
    rw [G_upper hy.2,he (maps_F hc h1 hy),DV_F_sector hc h1 hy]
  · intro x hx
    have hh : gradient (V c) =ᶠ[𝓝 x] DV c :=
      he.eventuallyEq_of_mem ((open_pos _).mem_nhds hx)
    rw [hh.fderiv_eq,he hx,(eq_upper (maps_DV hc h1 hx).2).fderiv_eq,
      det_DV_mul_det_F hc h1 hx]

end CapillaryBS.Dual
