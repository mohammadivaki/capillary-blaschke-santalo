import CapillaryBS.JensenCap

/-! # The strict Jensen inequalities for the power and logarithm

We use the supporting lines at one. With X = (l/s)^(n+1), the
two functions are X^a for 0 < a < 1 and log X.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology CapillaryLp.Steiner CapillaryBS.Dual
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS.Jensen
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {u : E (n+1)} {h : E (n+1) → ℝ}

variable {α l s : ℝ}

def score (n : ℕ) (l s : ℝ) := (n+1:ℝ)*(log l-log s)

def moment (n : ℕ) (l s : ℝ) := l^(n+2) / s^(n+1)

def exponent (n : ℕ) (α : ℝ) := -α / (n+1:ℝ)

theorem exponent_pos (n : ℕ) (hα : α < 0) : 0 < exponent n α :=
  div_pos (neg_pos.mpr hα) (by positivity)

theorem exponent_lt_one (hα : -(n+1:ℝ) < α) : exponent n α < 1 :=
  (div_lt_one (by positivity : 0 < (n+1:ℝ))).mpr (by linarith)

theorem exp_score (n : ℕ) (hl : 0 < l) (hs : 0 < s) :
    l * exp (score n l s) = moment n l s := by
  rw [score,← Nat.cast_succ,Real.exp_natCast_mul,exp_sub,exp_log hl,exp_log hs,moment,
    pow_succ l (n+1),div_pow,← mul_div_assoc,mul_comm l]

theorem score_ne (n : ℕ) (hl : 0 < l) (hs : 0 < s) (hne : s ≠ l) : score n l s ≠ 0 := by
  apply mul_ne_zero (by positivity : (n+1:ℝ) ≠ 0)
  intro he
  have hh := congrArg Real.exp (sub_eq_zero.mp he)
  rw [exp_log hl,exp_log hs] at hh
  exact hne hh.symm

theorem jensen_pow (hl : 0 < l) (hs : 0 < s)
    (hα : -(n+1:ℝ) < α) (hα' : α < 0) :
    (s/l)^α * l ≤ l + exponent n α * (moment n l s - l) ∧
    ((s/l)^α * l = l + exponent n α * (moment n l s - l) → s = l) := by
  by_cases h : s = l
  · subst s
    rw [← exp_score n hl hl,score,div_self hl.ne',Real.one_rpow,sub_self,mul_zero,
      exp_zero,mul_one,one_mul,sub_self,mul_zero,add_zero]
    exact ⟨le_rfl,fun _ => rfl⟩
  let a := exponent n α
  let X := score n l s
  have ha : 0 < a := exponent_pos n hα'
  have ha' : a < 1 := exponent_lt_one hα
  have he : exp (a*X) = (s/l)^α := by
    rw [Real.rpow_def_of_pos (div_pos hs hl),log_div hs.ne' hl.ne']
    congr 1
    unfold a exponent X score
    field_simp
    ring
  have hj := strictConvexOn_exp.2 (mem_univ X) (mem_univ 0) (score_ne n hl hs h)
    ha (sub_pos.mpr ha') (show a + (1-a) = 1 by ring)
  rw [smul_eq_mul,smul_eq_mul,mul_zero,add_zero,smul_eq_mul,smul_eq_mul,exp_zero,he] at hj
  have hh : (s/l)^α * l < l + a * (moment n l s - l) := by
    rw [← exp_score n hl hs]
    change (s/l)^α * l < l + a * (l * exp X - l)
    linarith only [mul_lt_mul_of_pos_right hj hl]
  exact ⟨hh.le, fun heq => (hh.ne heq).elim⟩

theorem jensen_log (n : ℕ) (hl : 0 < l) (hs : 0 < s) :
    l*log l ≤ l*log s + (1/(n+1:ℝ)) * (moment n l s - l) ∧
    (l*log l = l*log s + (1/(n+1:ℝ)) * (moment n l s - l) → s = l) := by
  by_cases h : s = l
  · subst s
    rw [← exp_score n hl hl,score,sub_self,mul_zero,exp_zero,mul_one,sub_self,mul_zero,add_zero]
    exact ⟨le_rfl,fun _ => rfl⟩
  have hj := Real.add_one_lt_exp (score_ne n hl hs h)
  have he : l*log l < l*log s + (1/(n+1:ℝ)) * (moment n l s - l) := by
    rw [← exp_score n hl hs]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (n+1:ℝ))
    rw [mul_add,mul_assoc (n+1:ℝ) (1/(n+1:ℝ)) _ |>.symm,
      mul_div_cancel₀ _ (by positivity : (n+1:ℝ) ≠ 0)]
    unfold score at *
    linarith only [mul_lt_mul_of_pos_left hj hl]
  exact ⟨he.le, fun heq => (he.ne heq).elim⟩

end CapillaryBS.Jensen
