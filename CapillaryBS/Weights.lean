import CapillaryBS.Tangent
import CapillaryBS.Dual
import CapillaryBS.Coordinates
import CapillaryBS.PLTails

/-! # The three densities of p. 8 -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryBS.Dual

theorem V_cont (c : ℝ) : Continuous (@V n c) := by
  have := z_continuous (n:=n)
  unfold V gaugeC root
  fun_prop

theorem V_zero (c : ℝ) : V c (0 : E (n+1)) = 0 := by
  simp [V, gaugeC, root, z_zero]

theorem V_bound (hc : 0 < c) (h1 : c < 1) (x : E (n+1)) :
    ‖x‖^2 ≤ 2 * V c x := by
  have hd := sin_sq_pos hc h1
  have hr := root_sq hc h1 x
  have heg : (1-c^2) * gaugeC c x = c*|z x| + root c x := by
    rw [gaugeC,mul_div_cancel₀ _ hd.ne']
  have hu : root c x ≤ (1-c^2) * gaugeC c x := by
    rw [heg]
    exact le_add_of_nonneg_left (by positivity)
  have hsq := pow_le_pow_left₀ (show 0 ≤ root c x from sqrt_nonneg _) hu 2
  rw [V]
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [hsq,hr,sq_nonneg (c * z x),
    mul_nonneg hd.le (sq_nonneg (c * gaugeC c x))]

theorem ex_mid (x y : E d) :
    ex ((2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • y) = gm (ex x) (ex y) := by
  ext i
  change exp ((2:ℝ)⁻¹ * x i + (2:ℝ)⁻¹ * y i) = √(exp (x i)*exp (y i))
  rw [← exp_add,← exp_half]
  congr 1
  ring

theorem total_add (x y : E d) : total (x+y) = total x + total y := by
  simp [total,Finset.sum_add_distrib]

theorem total_smul (t : ℝ) (x : E d) : total (t • x) = t * total x := by
  simp [total, Finset.mul_sum]

theorem weight_mid (hc : 0 < c) (h1 : c < 1) {Φ Ψ : E (n+1) → ℝ}
    (h : ∀ x y, ⟪x,y⟫ ≤ Φ x + Ψ y) (x y : E (n+1)) :
    weight Φ x * weight (Ψ ∘ DV c) y ≤
      weight (V c) ((2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • y) ^ 2 := by
  have H := (inequality_22 hc h1 (ex_pos x) (ex_pos y)).trans (h _ _)
  unfold weight
  rw [← exp_add,sq,← exp_add,exp_le_exp,ex_mid,total_add,total_smul,total_smul]
  simp only [Function.comp_apply]
  linarith

theorem weight_tail (hc : 0 < c) (h1 : c < 1) (x : E (n+1)) :
    weight (V c) x ≤ exp ((n+1:ℝ)*2) * exp (-(1 * ‖x‖)) := by
  have hn : ‖x‖ ≤ ∑ i, |x i| := by
    have hu := Finset.sum_sq_le_sq_sum_of_nonneg
      (s:=Finset.univ) (f:=fun i => |x i|) (fun i _ => abs_nonneg _)
    simp only [sq_abs] at hu
    rw [← norm_sq] at hu
    exact le_of_sq_le_sq hu (by positivity)
  have hu : ∑ i, (x i + |x i|) ≤ ∑ i, ((ex x i)^2 / 2 + 2) := by
    apply Finset.sum_le_sum
    intro i _
    change x i + |x i| ≤ (exp (x i))^2 / 2 + 2
    rcases le_total 0 (x i) with h | h
    · rw [abs_of_nonneg h]
      nlinarith [add_one_le_exp (x i),sq_nonneg (exp (x i) - 2)]
    · rw [abs_of_nonpos h]
      nlinarith [sq_nonneg (exp (x i))]
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← norm_sq,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at hu
  rw [weight,← exp_add,exp_le_exp,total]
  linarith [V_bound hc h1 (ex x)]

theorem midpoint_tail {f g : E (n+1) → ℝ} (hc : 0 < c) (h1 : c < 1)
    (pg : 0 < g 0) (hm : ∀ x y, f x * g y ≤
      weight (V c) ((2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • y) ^ 2) :
    ∀ x, f x ≤ exp ((n+1:ℝ)*2) ^ 2 / g 0 * exp (-(1 * ‖x‖)) := by
  intro x
  have he := hm x 0
  rw [smul_zero,add_zero] at he
  have hu := he.trans (pow_le_pow_left₀ (show 0 ≤ weight (V c) _ from (exp_pos _).le)
    (weight_tail hc h1 _) 2)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹),
    mul_pow, sq (exp (-(1 * _))),← exp_add,show -(1 * ((2:ℝ)⁻¹ * ‖x‖)) +
    -(1 * (2⁻¹ * ‖x‖)) = -(1 * ‖x‖) by ring] at hu
  rwa [div_mul_eq_mul_div,le_div_iff₀ pg]

end CapillaryBS
