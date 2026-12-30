import CapillaryBS.General
import CapillaryBS.LinearContact

/-! # Lemma 2.4. The normals at the n horizontal coordinate points of the rim -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryBS.Dual
def rimPoint (c : ℝ) (i : Fin (n+1)) : E (n+1) :=
  EuclideanSpace.single i (√(1-c^2)) + c • axial n

theorem rim_coord {i : Fin (n+1)} (hi : i ≠ Fin.last n) (c : ℝ) :
    z (rimPoint c i) = c := by
  rw [rimPoint,z_add,z_smul,axis_z]
  simp [z,Ne.symm hi]

theorem rim_length {i : Fin (n+1)} (hi : i ≠ Fin.last n) (hc : 0 < c) (h1 : c < 1)
    (b : E (n+1)) :
    ‖diag b (rimPoint c i)‖^2 = (b i)^2*(1-c^2) + (z b)^2*c^2 := by
  have he : diag b (rimPoint c i) =
      EuclideanSpace.single i (b i * √(1-c^2)) + (z b*c) • axial n := by
    ext j
    rw [diag_apply]
    by_cases h : j = Fin.last n
    · subst j
      simp [rimPoint,axial,z,Ne.symm hi]
    · by_cases h' : j = i
      · subst j
        simp [rimPoint,axial,hi]
      · simp [rimPoint,axial,h,h']
  have hs (r : ℝ) : ‖(EuclideanSpace.single i r : E (n+1))‖^2 = r^2 := by
    rw [norm_sq,Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [he,norm_add_sq_real,real_inner_smul_right,inner_ax,norm_ax_sq,
    hs,mul_pow,Real.sq_sqrt (sin_sq_pos hc h1).le]
  simp [z,Ne.symm hi]
  ring

theorem rim_norm {i : Fin (n+1)} (hi : i ≠ Fin.last n) (hc : 0 < c) (h1 : c < 1) :
    ‖rimPoint c i‖ = 1 := by
  have H := rim_length hi hc h1 (ex 0)
  have he : diag (ex 0) (rimPoint c i) = rimPoint c i := by ext; simp [ex]
  rw [he] at H
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa [ex,z] using H

theorem lemma_2_4 (hc : 0 < c) (h1 : c < 1) (a : E (n+1)) (ha : ∀ i, 0 < a i)
    (h : ∀ v : E (n+1), ‖v‖ = 1 → z v = c →
      z (diag (WithLp.toLp 2 (fun i => (a i)⁻¹)) v) =
        c * ‖diag (WithLp.toLp 2 (fun i => (a i)⁻¹)) v‖) :
    ∀ i, a i = z a := by
  intro i
  by_cases hi : i = Fin.last n
  · subst i; rfl
  let b : E (n+1) := WithLp.toLp 2 (fun i => (a i)⁻¹)
  have he : z b * z (rimPoint c i) = c * ‖diag b (rimPoint c i)‖ :=
    h _ (rim_norm hi hc h1) (rim_coord hi c)
  rw [rim_coord hi,mul_comm] at he
  have H := rim_length hi hc h1 b
  rw [← mul_left_cancel₀ hc.ne' he] at H
  have hp (j : Fin (n+1)) : 0 < b j := inv_pos.mpr (ha j)
  have hh : b i = z b := by
    apply (sq_eq_sq₀ (hp i).le (hp (Fin.last n)).le).mp
    apply mul_right_cancel₀ (sin_sq_pos hc h1).ne'
    unfold z at H
    linarith only [H]
  exact inv_injective (show (a i)⁻¹ = (z a)⁻¹ from hh)

end CapillaryBS
