import CapillaryBS.Functional

/-! # Inequality (2.3) when the Legendre transform may take the value +∞

The nonnegative integral allows infinite mass in the first factor.
The second density vanishes wherever the Legendre transform is infinite.
-/
noncomputable section
open Real MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

def legendreTransform (Φ : E d → ℝ) (y : E d) : EReal :=
  ⨆ x, ((⟪x,y⟫ - Φ x : ℝ) : EReal)

theorem legendre_lowerSemicontinuous (Φ : E d → ℝ) :
    LowerSemicontinuous (legendreTransform Φ) := by
  refine lowerSemicontinuous_iSup (f := fun x y : E d => ((⟪x,y⟫ - Φ x : ℝ) : EReal)) ?_
  intro x
  exact (continuous_coe_real_ereal.comp
    (show Continuous (fun y => ⟪x,y⟫ - Φ x) by fun_prop)).lowerSemicontinuous

theorem legendre_density_bound (Φ : E d → ℝ) (x y : E d) :
    EReal.exp (-legendreTransform Φ y) ≤ ENNReal.ofReal (exp (Φ x - ⟪x,y⟫)) := by
  have he : ((⟪x,y⟫ - Φ x : ℝ) : EReal) ≤ legendreTransform Φ y :=
    le_iSup (fun u : E d => ((⟪u,y⟫ - Φ u : ℝ) : EReal)) x
  rw [← EReal.exp_coe,← neg_sub ⟪x,y⟫,EReal.coe_neg]
  exact EReal.exp_monotone (EReal.neg_le_neg_iff.mpr he)

theorem legendre_density_top {Φ : E d → ℝ} {y : E d} (h : legendreTransform Φ y = ⊤) :
    EReal.exp (-legendreTransform Φ y) = 0 := by simp [h]

private theorem ex_chart (f : E d → ℝ≥0∞) :
    (∫⁻ y in pos d, f y) = ∫⁻ x, ENNReal.ofReal (exp (total x)) * f (ex x) := by
  rw [← (ex_bij d).image_eq,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    MeasurableSet.univ (fun x _ => (ex_deriv x).hasFDerivWithinAt) (ex_bij d).injOn,
    setLIntegral_univ]
  apply lintegral_congr
  intro x
  rw [diag_det,abs_of_pos (Finset.prod_pos fun i _ => ex_pos x i),total,exp_sum]
  rfl

theorem lintegral_weight (Φ : E d → ℝ) :
    (∫⁻ x in pos d, ENNReal.ofReal (exp (-Φ x))) =
      ∫⁻ x, ENNReal.ofReal (weight Φ x) := by
  rw [ex_chart]
  apply lintegral_congr
  intro x
  rw [weight,exp_add,mul_comm,ENNReal.ofReal_mul (exp_pos _).le]

private def dualWeight (c : ℝ) (Φ : E (n+1) → ℝ) (y : E (n+1)) :=
  ENNReal.ofReal (exp (total y)) * EReal.exp (-legendreTransform Φ (DV c (ex y)))

private theorem dualWeight_measurable (hc : 0 < c) (h1 : c < 1)
    (Φ : E (n+1) → ℝ) : Measurable (dualWeight c Φ) := by
  have hd : Continuous ((DV (n:=n) c) ∘ ex) :=
    (Dual.contDiffOn_DV hc h1).continuousOn.comp_continuous ex_continuous ex_pos
  have hm := (legendre_lowerSemicontinuous Φ).measurable.comp hd.measurable
  exact total_continuous.rexp.measurable.ennreal_ofReal.mul
    (EReal.expHomeomorph.continuous.measurable.comp hm.neg)

private theorem dualWeight_mid (hc : 0 < c) (h1 : c < 1) (Φ : E (n+1) → ℝ)
    (x y : E (n+1)) : ENNReal.ofReal (weight Φ x) * dualWeight c Φ y ≤
      ENNReal.ofReal (weight (V c) ((2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • y)) ^ 2 := by
  have he := legendre_density_bound Φ (ex x) (DV c (ex y))
  have hl := inequality_22 hc h1 (ex_pos x) (ex_pos y)
  unfold dualWeight
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he zero_le) zero_le) ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (weight_strict _ _).le,
    ← ENNReal.ofReal_pow (weight_strict _ _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [weight,weight,← exp_add,← exp_add,sq,← exp_add,exp_le_exp,ex_mid,total_add,total_smul,total_smul]
  linarith only [hl]

private theorem midpoint_root {a b k : ℝ≥0∞} :
    a ^ (1-(2:ℝ)⁻¹) * b ^ ((2:ℝ)⁻¹) ≤ k ↔ a*b ≤ k ^ 2 := by
  rw [show (1-(2:ℝ)⁻¹) = (2:ℝ)⁻¹ by norm_num,
    ← ENNReal.mul_rpow_of_nonneg a b (by norm_num : (0:ℝ) ≤ 2⁻¹),
    ← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2), ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_two]

/-- The midpoint argument on p. 8 only needs measurability of Φ. -/
theorem inequality_23_measurable (hc : 0 < c) (h1 : c < 1)
    {Φ : E (n+1) → ℝ} (hΦ : Measurable Φ) :
    (∫⁻ x in pos (n+1), ENNReal.ofReal (exp (-Φ x))) *
        (∫⁻ y in pos (n+1), EReal.exp (-legendreTransform Φ (DV c y))) ≤
      (∫⁻ x in pos (n+1), ENNReal.ofReal (exp (-V c x))) ^ 2 := by
  have hf : Measurable (weight Φ) :=
    ((hΦ.comp ex_continuous.measurable).neg.add total_continuous.measurable).exp
  have hh := weight_cont (V_cont (n:=n) c)
  rw [lintegral_weight,lintegral_weight,ex_chart,← midpoint_root]
  apply TauCeti.hasPrekopaLeindler_volume (E (n+1)) (by norm_num) (by norm_num)
    hf.ennreal_ofReal (dualWeight_measurable hc h1 Φ) hh.measurable.ennreal_ofReal
  intro x y
  rw [midpoint_root,show 1-(2:ℝ)⁻¹ = (2:ℝ)⁻¹ by norm_num]
  exact dualWeight_mid hc h1 Φ x y

/-- Inequality (2.3) for every finite convex function, including unbounded conjugates. -/
theorem inequality_23_general (hc : 0 < c) (h1 : c < 1)
    {Φ : E (n+1) → ℝ} (hΦ : ConvexOn ℝ univ Φ) :
    (∫⁻ x in pos (n+1), ENNReal.ofReal (exp (-Φ x))) *
        (∫⁻ y in pos (n+1), EReal.exp (-legendreTransform Φ (DV c y))) ≤
      (∫⁻ x in pos (n+1), ENNReal.ofReal (exp (-V c x))) ^ 2 :=
  inequality_23_measurable hc h1 (continuousOn_univ.mp (hΦ.continuousOn isOpen_univ)).measurable

theorem lintegral_V_finite (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    (∫⁻ x in pos (n+1), ENNReal.ofReal (exp (-V c x))) < ∞ := by
  rw [lintegral_weight]
  have hi := PL.integrable (weight_cont (V_cont (n:=n) c)) (weight_strict _) one_pos
    (weight_tail hc h1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x => (exp_pos _).le))]
  exact ENNReal.ofReal_lt_top

end CapillaryBS
