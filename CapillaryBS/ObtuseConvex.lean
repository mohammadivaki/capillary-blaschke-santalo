import CapillaryBS.Pairing

/-! # Convexity in the squared coordinates at an obtuse angle -/

noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace CapillaryBS
open CapillaryBS.Dual Hessian
variable {n : ℕ} {c : ℝ}

/-- The sum for supplementary angles is linear in the squared coordinates. -/
theorem supplementary (hc : 0 < c) (h1 : c < 1) {x : E (n+1)} (hx : x ∈ pos (n+1)) :
    V (-c) (sqrtVec x) + V c (sqrtVec x) = (c^2 * z x + Q c x)/(1-c^2)^2 := by
  have he (i) : sqrtVec x i ^ 2 = x i := sq_sqrt (hx i).le
  have hr : root c (sqrtVec x) ^ 2 = Q c x := by
    rw [root_sq hc h1,norm_sq,Q]
    simp only [z,he]
  have hs : |z (sqrtVec x)| ^ 2 = z x := by rw [sq_abs]; exact he _
  rw [V,V,gaugeC,gaugeC,neg_sq,show root (-c) (sqrtVec x) = root c (sqrtVec x) by
    simp only [root,neg_sq]]
  calc
    _ = (c^2 * |z (sqrtVec x)|^2 + root c (sqrtVec x)^2)/(1-c^2)^2 := by
      rw [div_pow,div_pow]
      ring
    _ = _ := by rw [hr,hs]

/-- First sentence of Section 3, by the calculation in Lemma 2.1. -/
theorem obtuse_convex (n : ℕ) (hc : -1 < c) (h0 : c < 0) :
    ConvexOn ℝ (pos (n+1)) (fun x => V c (sqrtVec x)) := by
  have hp := neg_pos.mpr h0
  have h1 : -c < 1 := by linarith
  refine ⟨convex_pos _,?_⟩
  intro x hx y hy a b ha hb hab
  have hl := (lemma_2_1 n hp h1).2 hx hy ha hb hab
  have hs (p : E (n+1)) (h : p ∈ pos (n+1)) :
      V c (sqrtVec p) + V (-c) (sqrtVec p) =
        ((-c)^2 * z p + Q (-c) p)/(1-(-c)^2)^2 := by
    simpa only [neg_neg] using supplementary hp h1 h
  have he : V c (sqrtVec (a • x + b • y)) + V (-c) (sqrtVec (a • x + b • y)) =
      a * (V c (sqrtVec x) + V (-c) (sqrtVec x)) +
      b * (V c (sqrtVec y) + V (-c) (sqrtVec y)) := by
    rw [hs _ (convex_pos _ hx hy ha hb hab),hs _ hx,hs _ hy]
    simp only [Q,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,z_add,z_smul]
    ring
  simp only [smul_eq_mul] at hl ⊢
  linarith only [he,hl]

end CapillaryBS
