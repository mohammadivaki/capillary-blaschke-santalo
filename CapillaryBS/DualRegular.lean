import CapillaryBS.DualContact

/-! # The continuous gradient in Lemma 2.2

The two expressions for the supporting point agree on the common rim.
The supporting inequalities at x and y yield the first variation.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

theorem F_zero (c : ℝ) (n : ℕ) : F c (0 : E (n+1)) = 0 := by
  simp [F]

theorem F_edge (h : z y = c*‖y‖) : F c y = belt c y := by
  by_cases hy : y = 0
  · rw [hy,F_zero]
    simp [belt,hor,z_zero]
  have hr : ratio c y = 1-c^2 := by
    rw [ratio,h,← mul_assoc, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hy),sq]
  rw [F,belt,hr,hor,h]

theorem norm_F_le (hc : 0 < c) (h1 : c < 1) (y : E (n+1)) : ‖F c y‖ ≤ 4 * ‖y‖ := by
  by_cases hy : y = 0
  · rw [hy,F_zero,norm_zero,mul_zero]
  have hp := norm_pos_iff.mpr hy
  have hr : ratio c y ≤ 2 := by
    have hz : -‖y‖ ≤ c * z y := by
      have hh := mul_le_mul_of_nonneg_left (abs_le.mp (z_abs y)).1 hc.le
      linarith only [hh,mul_le_of_le_one_left hp.le h1.le]
    have hr : -1 ≤ c * z y / ‖y‖ := (le_div_iff₀ hp).mpr (by linarith)
    unfold ratio
    linarith only [hr]
  rw [F,norm_smul,Real.norm_eq_abs,abs_of_pos (ratio_pos hc h1 hp)]
  calc
    _ ≤ 2 * (‖y‖ + ‖(c*‖y‖) • axial n‖) :=
      mul_le_mul hr (norm_sub_le _ _) (norm_nonneg _) (by norm_num)
    _ ≤ 4 * ‖y‖ := by
      rw [norm_smul,axis_norm,Real.norm_eq_abs,abs_of_pos (mul_pos hc hp)]
      linarith only [mul_le_of_le_one_left hp.le h1.le]

theorem continuous_F (hc : 0 < c) (h1 : c < 1) : Continuous (F (n := n) c) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst y
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε/4,by positivity,?_⟩
    intro x hx
    rw [F_zero,dist_zero_right]
    rw [dist_zero_right] at hx
    linarith only [norm_F_le hc h1 x,hx]
  exact (smooth_F c (norm_pos_iff.mpr hy)).continuousAt

theorem continuous_G (hc : 0 < c) (h1 : c < 1) : Continuous (G (n := n) c) := by
  have hb : Continuous (belt (n := n) c) :=
    (continuous_const (y := 1-c^2)).smul (continuous_id.sub ((z_cont n).smul (continuous_const (y := axial n))))
  have hl : Continuous (fun y : E (n+1) => -F c (-y)) :=
    ((continuous_F hc h1).comp continuous_neg).neg
  have hn : Continuous (fun y : E (n+1) => c*‖y‖) := continuous_const.mul continuous_norm
  refine Continuous.if_le (hb.if_le hl (z_cont n).neg hn ?_) (continuous_F hc h1)
    (z_cont n) hn ?_
  · intro y hy
    have he : z (-y) = c*‖-y‖ := by rw [z_neg,norm_neg]; exact hy
    rw [F_edge he,belt,belt,hor,hor,z_neg,neg_smul]
    module
  · intro y hy
    have hz : -z y ≤ c*‖y‖ := by rw [hy]; exact neg_le_self (by positivity)
    rw [ite_eq_left hz,F_edge hy]

theorem Vstar_grad (hc : 0 < c) (h1 : c < 1) (x : E (n+1)) :
    HasGradientAt (Vstar c) (G c x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hg := (continuous_G (n := n) hc h1).continuousAt (x := x)
  filter_upwards [hg.eventually (Metric.ball_mem_nhds _ hε)] with y hy
  rw [dist_eq_norm] at hy
  have hp : 0 ≤ Vstar c y - Vstar c x - ⟪G c x,y-x⟫ := by
    linarith only [subgradient hc h1 x y]
  rw [Real.norm_eq_abs,abs_of_nonneg hp]
  apply le_trans _ (mul_le_mul_of_nonneg_right hy.le (norm_nonneg (y-x)))
  apply le_trans _ (real_inner_le_norm (G c y - G c x) (y-x))
  have hh := subgradient hc h1 y x
  rw [← neg_sub y x,inner_neg_right] at hh
  rw [inner_sub_left]
  linarith only [hh]

theorem gradient_Vstar (hc : 0 < c) (h1 : c < 1) :
    gradient (Vstar (n := n) c) = G c :=
  funext fun x => (Vstar_grad hc h1 x).gradient

theorem contDiff_Vstar (hc : 0 < c) (h1 : c < 1) :
    ContDiff ℝ 1 (Vstar (n := n) c) := by
  rw [contDiff_one_iff_hasFDerivAt]
  exact ⟨(InnerProductSpace.toDual ℝ _ ) ∘ G c,
    (InnerProductSpace.toDual ℝ _).continuous.comp (continuous_G hc h1),
    fun x => (Vstar_grad hc h1 x).hasFDerivAt⟩

theorem subgradient_unique (hc : 0 < c) (h1 : c < 1) {p : E (n+1)}
    (hp : ∀ y, Vstar c x + ⟪p,y-x⟫ ≤ Vstar c y) : G c x = p := by
  have hm : IsLocalMin (fun y => Vstar c y - InnerProductSpace.toDual ℝ _ p y) x := by
    refine Eventually.of_forall fun y => ?_
    change Vstar c x - ⟪p,x⟫ ≤ Vstar c y - ⟪p,y⟫
    have hh := hp y
    rw [inner_sub_right] at hh
    linarith only [hh]
  apply (InnerProductSpace.toDual ℝ _).injective
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero ((Vstar_grad hc h1 x).hasFDerivAt.fun_sub
    (InnerProductSpace.toDual ℝ _ p).hasFDerivAt))

end CapillaryBS.Dual
