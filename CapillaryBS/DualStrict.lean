import CapillaryBS.DualStrictHessian

/-! # The inverse function theorem in Lemma 2.3

We prove surjectivity by the angular construction and injectivity by
strict convexity. Since the Hessian is positive definite, the local
inverse is smooth and agrees with F by injectivity.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

theorem smooth_V (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) :
    ContDiffAt ℝ ∞ (V c) x :=
  (((gauge_smooth hc h1 (show 0 < z x from hx _)).1.pow 2).fun_div contDiffAt_const
    (by norm_num : (2:ℝ) ≠ 0))

theorem positive_definite_V (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) :
    (∀ v w, ⟪fderiv ℝ (gradient (V c)) x v,w⟫ = ⟪v,fderiv ℝ (gradient (V c)) x w⟫) ∧
    ∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient (V c)) x v,v⟫ := by
  have he : gradient (V c) =ᶠ[𝓝 x] DV c := by
    filter_upwards [(open_pos _).mem_nhds hx] with y hy using (DV_grad hc h1 hy).gradient
  rw [he.fderiv_eq]
  exact ⟨hessian_symmetric hc h1 hx,fun _ hv => hessian_pos hc h1 hx hv⟩

theorem hessian_injective (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) :
    Function.Injective (fderiv ℝ (DV c) x) := by
  intro v w h
  by_contra he
  have hh := hessian_pos hc h1 hx (sub_ne_zero.mpr he)
  rw [map_sub,h,sub_self,inner_zero_left] at hh
  exact lt_irrefl _ hh

def hessianEquiv (hc : 0 < c) (h1 : c < 1) (hx : x ∈ pos (n+1)) :
    E (n+1) ≃L[ℝ] E (n+1) :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ (DV c) x).toLinearMap
    (hessian_injective hc h1 hx)).toContinuousLinearEquiv

theorem bijOn_DV (hc : 0 < c) (h1 : c < 1) :
    BijOn (DV c) (pos (n+1)) (sector c) :=
  ⟨maps_DV hc h1,injOn_DV_strict hc h1,surjOn_DV hc h1⟩

theorem inverse_smooth (hc : 0 < c) (h1 : c < 1) :
    ContDiffOn ℝ ∞ (F (n:=n) c) (sector c) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (bijOn_DV hc h1).surjOn hy
  have hf := smooth_DV hc h1 (show 0 < z x from hx _)
  have hd : HasFDerivAt (DV c) (hessianEquiv hc h1 hx : E (n+1) →L[ℝ] E (n+1)) x :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hs := hf.hasStrictFDerivAt hd (by simp)
  have hi := hf.to_localInverse hd (by simp)
  apply ContDiffAt.contDiffWithinAt
  apply hi.congr_of_eventuallyEq
  filter_upwards [hs.localInverse_tendsto ((open_pos _).mem_nhds hx),
    hs.eventually_right_inverse,(open_sector c n).mem_nhds hy] with v hv he hw
  exact injOn_DV_strict hc h1 (maps_F hc h1 hw) hv ((DV_F_sector hc h1 hw).trans he.symm)

end CapillaryBS.Dual
