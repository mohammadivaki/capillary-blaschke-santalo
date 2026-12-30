import CapillaryBS.Basic

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology
namespace CapillaryBS.PL
set_option maxHeartbeats 1300000

variable {d : ℕ} {f g h : E d → ℝ}

private theorem radial {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    Integrable (fun x : E d => ‖x‖^k * Real.exp (-(δ * ‖x‖))) := by
  cases d with
  | zero =>
    have h : Continuous (fun x : E 0 => ‖x‖^k * Real.exp (-(δ * ‖x‖))) := by fun_prop
    apply h.integrable_of_hasCompactSupport
    exact Set.Finite.isCompact (Set.Subsingleton.finite (fun _ _ _ _ => by ext i; exact Fin.elim0 i))
  | succ d =>
    apply (integrable_fun_norm_addHaar _ (f := fun y : ℝ => y^k * Real.exp (-(δ*y)))).2
    have H := integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -(1:ℝ) < ((Module.finrank ℝ (E (d+1))-1+k:ℕ) : ℝ) by
        exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) (show (0:ℝ) < 1 by norm_num) hd
    simpa only [smul_eq_mul,Real.rpow_natCast, Real.rpow_one, neg_mul, pow_add, mul_assoc] using H

private theorem weighted (hf : Continuous f) (pf : ∀ x, 0 < f x) {C δ : ℝ} (hd : 0 < δ)
    (bound : ∀ x, f x ≤ C * Real.exp (-(δ * ‖x‖))) (k : ℕ) :
    Integrable (fun x => ‖x‖^k * f x) := by
  apply ((radial (d := d) hd k).const_mul C).mono' (by fun_prop)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (pf x).le),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (bound x) (by positivity)

/-- Exponential decay of the three densities in logarithmic coordinates implies integrability. -/
theorem integrable (hf : Continuous f) (pf : ∀ x, 0 < f x) {C δ : ℝ} (hd : 0 < δ)
    (bound : ∀ x, f x ≤ C * Real.exp (-(δ * ‖x‖))) : Integrable f := by
  simpa only [pow_zero, one_mul] using weighted hf pf hd bound 0

/-- We use the first moment to determine the translation in the equality case. -/
theorem moment (hf : Continuous f) (pf : ∀ x, 0 < f x) {C δ : ℝ} (hd : 0 < δ)
    (bound : ∀ x, f x ≤ C * Real.exp (-(δ * ‖x‖))) :
    Integrable (fun x => ‖x‖ * f x) := by
  simpa only [pow_one] using weighted hf pf hd bound 1

end CapillaryBS.PL
