import CapillaryBS.PLQuantile
import CapillaryBS.PLIncrements

/-! # Parallel cuts in the equality case of Prékopa–Leindler -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology
namespace CapillaryBS.PL
set_option maxHeartbeats 1300000

variable {d : ℕ} {f g h : E d → ℝ}

variable {e : E d} {a b : ℝ}

theorem Triple.cdf (T : Triple f g h) (e : E d) (a b : ℝ) :
    mass f e a * mass g e b ≤ mass h e ((a+b)/2) ^ 2 := by
  apply T.cut (measurable_half e _) (measurable_half e _) (measurable_half e _)
  intro x hx y hy
  change ⟪x,e⟫ ≤ a at hx
  change ⟪y,e⟫ ≤ b at hy
  change ⟪(2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • y,e⟫ ≤ _
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith

theorem Triple.cdf_compl (T : Triple f g h) (e : E d) (a b : ℝ) :
    ((∫ x, f x) - mass f e a) * ((∫ x, g x) - mass g e b) ≤
      ((∫ x, h x) - mass h e ((a+b)/2)) ^ 2 := by
  have diff {φ : E d → ℝ} (D : Density φ) (t : ℝ) :
      (∫ x, φ x) - mass φ e t = ∫ x in (half e t)ᶜ, φ x :=
    sub_eq_iff_eq_add'.mpr (integral_add_compl (measurable_half e t) D.int).symm
  rw [diff T.first, diff T.second,diff T.third]
  apply T.cut (measurable_half e _).compl (measurable_half e _).compl
    (measurable_half e _).compl
  intro x hx y hy
  change ¬ ⟪x,e⟫ ≤ a at hx
  change ¬ ⟪y,e⟫ ≤ b at hy
  change ¬ ⟪(2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • y,e⟫ ≤ _
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith

theorem Triple.q_le (T : Triple f g h) (he : e ≠ 0) (ha : a < 0) (hb : b < 0) :
    2 * q h e ((a+b)/2) ≤ q f e a + q g e b := by
  have p := T.cdf e (q f e a) (q g e b)
  rw [T.first.q_mass he ha,T.second.q_mass he hb,T.left,T.right,
    mul_mul_mul_comm,← Real.exp_add,show a+b = (a+b)/2+(a+b)/2 by ring,Real.exp_add,
    ← mul_mul_mul_comm,← sq] at p
  have hm : 0 ≤ mass h e ((q f e a + q g e b)/2) := integral_nonneg (fun x => (T.third.pos x).le)
  have hs : (∫ x, h x) * Real.exp ((a+b)/2) ≤ mass h e ((q f e a + q g e b)/2) :=
    le_of_sq_le_sq p hm
  rw [← T.third.q_mass he (show (a+b)/2 < 0 by linarith),(T.third.mono he).le_iff_le] at hs
  linarith

theorem Triple.q_eq (T : Triple f g h) (he : e ≠ 0) (ha : a < 0) :
    2 * q h e a = q f e a + q g e a := by
  have hl := T.q_le he ha ha
  rw [show (a+a)/2 = a by ring] at hl
  apply le_antisymm hl
  have p := T.cdf_compl e (q f e a) (q g e a)
  rw [T.first.q_mass he ha,T.second.q_mass he ha,T.left,T.right,← sq] at p
  have hm : 0 ≤ (∫ x, h x) - mass h e ((q f e a + q g e a)/2) := by
    rw [sub_nonneg, mass]
    exact setIntegral_le_integral T.third.int (Eventually.of_forall fun x => (T.third.pos x).le)
  have hs := le_of_sq_le_sq p hm
  rw [sub_le_sub_iff_left,← T.third.q_mass he ha,(T.third.mono he).le_iff_le] at hs
  linarith

/-- All cuts of the first density move by the same amount in a fixed direction. -/
theorem Triple.shift (T : Triple f g h) (he : e ≠ 0) :
    ∃ c : ℝ, ∀ x, mass f e x = mass h e (x+c) := by
  have mid : ∀ u < (0:ℝ), ∀ v < (0:ℝ),
      q f e ((u+v)/2) + q g e ((u+v)/2) ≤ q f e u + q g e v := by
    intro u hu v hv
    rw [← T.q_eq he (show (u+v)/2 < 0 by linarith)]
    exact T.q_le he hu hv
  refine ⟨(q g e (-1) - q f e (-1))/2,?_⟩
  intro x
  obtain ⟨a,ha,rfl⟩ := T.first.q_onto he x
  have H := increments mid (fun _ hy => T.first.q_cont he hy)
    (fun _ hy => T.second.q_cont he hy) ha (show (-1:ℝ) < 0 by norm_num)
  rw [show q f e a + (q g e (-1) - q f e (-1))/2 = q h e a by
    linarith only [H,T.q_eq he ha], T.first.q_mass he ha,T.third.q_mass he ha,T.left]

end CapillaryBS.PL
