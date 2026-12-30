import CapillaryBS.Weights
import CapillaryBS.PLEquality

/-! # Inequality (2.3) and its equality statement -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryBS.Dual

def mass (Φ : E d → ℝ) := ∫ x in pos d, exp (-Φ x)

theorem weight_cont {Φ : E d → ℝ} (hΦ : Continuous Φ) : Continuous (weight Φ) :=
  ((hΦ.comp ex_continuous).neg.add total_continuous).rexp

theorem weight_strict (Φ : E d → ℝ) (x : E d) : 0 < weight Φ x := exp_pos _

theorem weight_dual_cont (hc : 0 < c) (h1 : c < 1)
    {Ψ : E (n+1) → ℝ} (hΨ : Continuous Ψ) : Continuous (weight (Ψ ∘ DV c)) := by
  have hd : Continuous ((DV (n:=n) c) ∘ ex) :=
    (contDiffOn_DV hc h1).continuousOn.comp_continuous ex_continuous ex_pos
  exact ((hΨ.comp hd).neg.add total_continuous).rexp

theorem ex_add (x y : E d) : ex (x+y) = diag (ex y) (ex x) := by
  ext i
  exact (exp_add (x i) (y i)).trans (mul_comm _ _)

/-- The limit as all coordinates go to minus infinity on p. 9.
The parameter r is the exponential of their common value. -/
theorem remove_constant (c : ℝ) {Φ : E (n+1) → ℝ} (hΦ : Continuous Φ)
    (h0 : Φ 0 = 0) {a : ℝ} (ha : 0 < a) {w : E (n+1)}
    (hw : ∀ x, weight Φ x = a * weight (V c) (x+w)) :
    ∀ x ∈ pos (n+1), Φ x = V c (diag (ex w) x) := by
  have he : ∀ x ∈ pos (n+1), V c (diag (ex w) x) - Φ x = log a + total w := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := (ex_bij _).surjOn hx
    have H := congrArg log (hw t)
    rw [weight,weight,log_mul ha.ne' (exp_pos _).ne',log_exp,log_exp,
      total_add,ex_add] at H
    linarith
  let v : E (n+1) := ex 0
  have hC : Continuous (fun r : ℝ => V c (diag (ex w) (r • v)) - Φ (r • v)) :=
    ((V_cont c).comp ((diag (ex w)).continuous.comp
      (continuous_id.smul continuous_const))).sub (hΦ.comp (continuous_id.smul continuous_const))
  have hl : V c (diag (ex w) ((0:ℝ) • v)) - Φ ((0:ℝ) • v) = log a + total w := by
    apply tendsto_nhds_unique (hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[>] (0:ℝ)) _)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (he _ (fun i => mul_pos (show 0 < r from hr) (ex_pos 0 i))).symm
  rw [zero_smul,map_zero,V_zero,h0,sub_self] at hl
  intro x hx
  linarith [he x hx]

/-- It suffices that the two finite continuous potentials satisfy Fenchel's
inequality. In particular no tail or integrability assumptions are needed. -/
theorem inequality_23 (hc : 0 < c) (h1 : c < 1) {Φ Ψ : E (n+1) → ℝ}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (h : ∀ x y, ⟪x,y⟫ ≤ Φ x + Ψ y) :
    mass Φ * mass (Ψ ∘ DV c) ≤ mass (V (n:=n) c) ^ 2 ∧
    (Φ 0 = 0 → mass Φ * mass (Ψ ∘ DV c) = mass (V (n:=n) c) ^ 2 →
      ∃ w, ∀ x ∈ pos (n+1), Φ x = V c (diag (ex w) x)) := by
  have hf := weight_cont hΦ
  have hg := weight_dual_cont hc h1 hΨ
  have hh := weight_cont (V_cont (n:=n) c)
  have pf := weight_strict Φ
  have pg := weight_strict (Ψ ∘ DV c)
  have ph := weight_strict (V (n:=n) c)
  have mid := weight_mid hc h1 h
  have tf := midpoint_tail hc h1 (pg 0) mid
  have tg := midpoint_tail (f:=weight (Ψ ∘ DV c)) hc h1 (pf 0)
    (fun x y => by rw [mul_comm,add_comm ((2:ℝ)⁻¹ • x)]; exact mid y x)
  have th := weight_tail (n:=n) hc h1
  have iF := PL.integrable hf pf one_pos tf
  have iG := PL.integrable hg pg one_pos tg
  have iH := PL.integrable hh ph one_pos th
  unfold mass
  rw [← integral_weight,← integral_weight,← integral_weight]
  refine ⟨PL.inequality hf hg hh pf pg ph iF iG iH mid, ?_⟩
  intro h0 he
  obtain ⟨a,w,ha,hw⟩ := PL.equality hf hg hh pf pg ph iF iG iH mid
    (PL.moment hf pf one_pos tf) (PL.moment hh ph one_pos th) he
  exact ⟨w,remove_constant c hΦ h0 ha hw⟩

end CapillaryBS
