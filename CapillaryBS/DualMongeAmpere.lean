import CapillaryBS.DualHessian

/-! # The Monge–Ampère measure in Lemma 2.2

The image of the entire closed belt is contained in the horizontal
hyperplane. The gradients on the two open cones have opposite signs in
the last coordinate. Thus the change of variables counts each image
point outside this hyperplane once.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

def subdifferentialImage (f : E (n+1) → ℝ) (A : Set (E (n+1))) :=
  {p | ∃ x ∈ A, ∀ y, f x + ⟪p,y-x⟫ ≤ f y}

def mongeAmpere (f : E (n+1) → ℝ) (A : Set (E (n+1))) :=
  volume (subdifferentialImage f A)

theorem subdifferentialImage_Vstar (hc : 0 < c) (h1 : c < 1) (A : Set (E (n+1))) :
    subdifferentialImage (Vstar c) A = G c '' A := by
  ext p
  constructor
  · rintro ⟨x,hx,hp⟩
    exact ⟨x,hx,subgradient_unique hc h1 hp⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,subgradient hc h1 x⟩

theorem inverse_G (hc : 0 < c) (h1 : c < 1) (hy : y ∈ caps c) :
    (if 0 < z (G c y) then DV c (G c y) else -DV c (-G c y)) = y := by
  change c*‖y‖ < |z y| at hy
  rcases lt_abs.mp hy with hi|hi
  · rw [G_upper hi,ite_eq_left (F_upper hc h1 hi),DV_F hc h1 hi]
  · have hh : c*‖-y‖ < z (-y) := by rw [norm_neg,z_neg]; linarith
    have hz := F_upper hc h1 hh
    rw [G_lower hc (show c*‖y‖ < -z y by linarith),z_neg,
      ite_eq_right (not_lt.mpr (neg_nonpos.mpr hz.le)),neg_neg,DV_F hc h1 hh,neg_neg]

theorem injOn_G (hc : 0 < c) (h1 : c < 1) : InjOn (G (n:=n) c) (caps c) := by
  have he : LeftInvOn (fun p : E (n+1) => if 0 < z p then DV c p else -DV c (-p))
      (G c) (caps c) := fun _ hy => inverse_G hc h1 hy
  exact he.injOn

theorem horizontal_null (n : ℕ) : volume {p : E (n+1) | z p = 0} = 0 := by
  apply Measure.addHaar_submodule volume (LinearMap.ker (coord n).toLinearMap)
  intro h
  have hp : axial n ∈ LinearMap.ker (coord n).toLinearMap := by rw [h]; trivial
  change z (axial n) = 0 at hp
  rw [axis_z] at hp
  exact one_ne_zero hp

theorem null_belt_image (c : ℝ) (A : Set (E (n+1))) :
    volume (G c '' A) = volume (G c '' (A ∩ caps c)) := by
  apply le_antisymm _ (measure_mono (image_mono inter_subset_left))
  have hs : G c '' A ⊆ G c '' (A ∩ caps c) ∪ {p | z p = 0} := by
    rintro _ ⟨y,hy,rfl⟩
    by_cases h : c*‖y‖ < |z y|
    · exact Or.inl ⟨y,⟨hy,h⟩,rfl⟩
    right
    change z (G c y) = 0
    rw [G_belt (not_lt.mp h),belt,z_smul,z_hor,mul_zero]
  apply le_trans (measure_mono hs)
  apply le_trans (measure_union_le _ _)
  rw [horizontal_null,add_zero]

theorem det_G_nonneg (hc : 0 < c) (h1 : c < 1) (hy : y ∈ caps c) :
    0 ≤ (fderiv ℝ (G c) y).det := by
  rw [det_G_caps hc h1 hy]
  have hn : 0 < ‖y‖ :=
    lt_of_lt_of_le (lt_of_le_of_lt (by positivity : 0 ≤ c*‖y‖) hy) (z_abs y)
  exact pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀
    ((mul_le_mul_of_nonneg_left (z_abs y) hc.le).trans (mul_le_of_le_one_left hn.le h1.le))
      hn.le)) _

theorem mongeAmpere_Vstar (hc : 0 < c) (h1 : c < 1) {A : Set (E (n+1))}
    (hA : MeasurableSet A) :
    mongeAmpere (Vstar c) A = ∫⁻ y in A ∩ caps c, ENNReal.ofReal ((1-c*|z y|/‖y‖)^(n+2)) := by
  have hs := hA.inter (open_caps n c).measurableSet
  have hd : ∀ y ∈ A ∩ caps c, HasFDerivWithinAt (G c) (fderiv ℝ (G c) y) (A ∩ caps c) y :=
    fun _ hy => (caps_derivative hc hy.2).hasFDerivWithinAt
  rw [mongeAmpere,subdifferentialImage_Vstar hc h1,null_belt_image,
    ← lintegral_abs_det_fderiv_eq_addHaar_image volume hs hd ((injOn_G hc h1).mono inter_subset_right)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with y hy
  rw [abs_of_nonneg (det_G_nonneg hc h1 hy.2),det_G_caps hc h1 hy.2]

/-- Lemma 2.2 with the ambient dimension written as n+1. -/
theorem lemma_2_2 (hc : 0 < c) (h1 : c < 1) :
    ContDiff ℝ 1 (Vstar (n:=n) c) ∧
    (∀ y : E (n+1), |z y| ≤ c*‖y‖ → gradient (Vstar c) y = (1-c^2) • hor y) ∧
    (∀ y : E (n+1), |z y| < c*‖y‖ → (fderiv ℝ (gradient (Vstar c)) y).det = 0) ∧
    (∀ y ∈ caps (n:=n) c,
      (fderiv ℝ (gradient (Vstar c)) y).det = (1-c*|z y|/‖y‖)^(n+2)) ∧
    ∀ A : Set (E (n+1)), MeasurableSet A →
      mongeAmpere (Vstar c) A = ∫⁻ y in A ∩ caps c, ENNReal.ofReal ((1-c*|z y|/‖y‖)^(n+2)) := by
  simp only [gradient_Vstar hc h1]
  exact ⟨contDiff_Vstar hc h1,fun _ hy => G_belt hy,fun _ hy => det_G_belt hy,
    fun _ hy => det_G_caps hc h1 hy,fun _ hA => mongeAmpere_Vstar hc h1 hA⟩

end CapillaryBS.Dual
