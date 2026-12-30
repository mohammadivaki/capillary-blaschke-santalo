import CapillaryBS.Basic

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology
namespace CapillaryBS.PL
set_option maxHeartbeats 1300000

variable {d : ℕ} {f g h : E d → ℝ}

/- In logarithmic mass coordinates, cutting Prékopa–Leindler by two parallel
halfspaces yields F(u)+G(v) ≥ F((u+v)/2)+G((u+v)/2) for the corresponding
projection quantiles. Consecutive increments on a uniform mesh interlace.
Summing and then sending the mesh width to zero yields equal increments. -/

variable {F G : ℝ → ℝ} {a b : ℝ}

private theorem mesh (mid : ∀ u < (0:ℝ), ∀ v < (0:ℝ),
    F ((u+v)/2) + G ((u+v)/2) ≤ F u + G v)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (hn : a + n*r + r < 0) :
    F (a + n*r) - F a ≤ G (a + n*r + r) - G (a+r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hn ⊢
    have h := ih (by linarith)
    have h' := mid (a+n*r) (by linarith) (a+n*r+r+r) hn
    rw [show (a+n*r+(a+n*r+r+r))/2 = a+n*r+r by ring] at h'
    linarith

private theorem increments_le (mid : ∀ u < (0:ℝ), ∀ v < (0:ℝ),
    F ((u+v)/2) + G ((u+v)/2) ≤ F u + G v)
    (hG : ∀ x < (0:ℝ), ContinuousAt G x)
    (hab : a ≤ b) (hb : b < 0) : F b - F a ≤ G b - G a := by
  let r (n : ℕ) := (b-a)/(n:ℝ)
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have shift (x : ℝ) : Tendsto (fun n => x + r n) atTop (𝓝 x) := by
    simpa only [add_zero] using hr.const_add x
  apply ge_of_tendsto (((hG b hb).tendsto.comp (shift b)).sub
    ((hG a (hab.trans_lt hb)).tendsto.comp (shift a)))
  filter_upwards [eventually_gt_atTop 0,(shift b).eventually_lt_const hb] with n hn hn'
  have he : a + n * r n = b := by
    unfold r
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    ring
  have h := mesh (a := a) mid (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)) n
    (by change a + n * r n + r n < 0; rwa [he])
  change F (a + n * r n) - F a ≤ G (a + n*r n + r n) - G (a+r n) at h
  rw [he] at h
  exact h

theorem increments (mid : ∀ u < (0:ℝ), ∀ v < (0:ℝ),
    F ((u+v)/2) + G ((u+v)/2) ≤ F u + G v)
    (hF : ∀ x < (0:ℝ), ContinuousAt F x) (hG : ∀ x < (0:ℝ), ContinuousAt G x)
    (ha : a < 0) (hb : b < 0) : F a - G a = F b - G b := by
  have mid' : ∀ u < (0:ℝ), ∀ v < (0:ℝ), G ((u+v)/2) + F ((u+v)/2) ≤ G u + F v := by
    intro u hu v hv
    simpa only [add_comm v u,add_comm (F _) (G _)] using mid v hv u hu
  rcases le_total a b with h|h
  · linarith only [increments_le mid hG h hb,increments_le mid' hF h hb]
  · linarith only [increments_le mid hG h ha,increments_le mid' hF h ha]

end CapillaryBS.PL
