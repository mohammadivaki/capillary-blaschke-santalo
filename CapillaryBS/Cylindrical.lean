import CapillaryBS.Model

/-! # The polar of C and the scale in (2.1), p. 5 -/

noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace
namespace CapillaryBS
open CapillaryBS.Dual
variable {n : ℕ} {c : ℝ} {x : E (n+1)}

def polarLens (n : ℕ) (hc : 0 < c) (h1 : c < 1) :=
  (lens n hc h1).polarBody (lens_center n hc h1)

theorem support_polarLens (hc : 0 < c) (h1 : c < 1) (x : E (n+1)) :
    (polarLens n hc h1).innerSupportFun x = gaugeC c x := by
  rw [polarLens,← ConvexBody.gauge_eq_innerSupportFun_polarBody,equation_21]

theorem scale_frontier_iff (hc : 0 < c) (h1 : c < 1) (x : E (n+1))
    {t : ℝ} (ht : 0 < t) :
    t⁻¹ • x ∈ frontier (lens n hc h1 : Set (E (n+1))) ↔ t = gaugeC c x := by
  rw [← gauge_eq_one_iff_mem_frontier (lens n hc h1).convex
    (mem_interior_iff_mem_nhds.mp (lens_center n hc h1)),
    gauge_smul_of_nonneg (inv_nonneg.mpr ht.le),smul_eq_mul,equation_21,
    ← div_eq_inv_mul,div_eq_iff ht.ne',one_mul,eq_comm]

theorem unique_scale (hc : 0 < c) (h1 : c < 1) (hx : x ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ t⁻¹ • x ∈ frontier (lens n hc h1 : Set (E (n+1))) := by
  have hp := Dual.gauge_pos hc h1 (norm_pos_iff.mpr hx)
  refine ⟨gaugeC c x,⟨hp,(scale_frontier_iff hc h1 x hp).mpr rfl⟩,?_⟩
  exact fun _ ht => (scale_frontier_iff hc h1 x ht.1).mp ht.2

/-- The cylindrical part has squared radius 1/(1-c²). -/
def polarCylinder (n : ℕ) (c : ℝ) : Set (E (n+1)) :=
  {y | (1-c^2) * ‖hor y‖^2 = 1 ∧ (1-c^2) * |z y| ≤ c}

/-- The two spheroidal caps have centres on the axis at heights ±c/(1-c²). -/
def polarEnds (n : ℕ) (c : ℝ) : Set (E (n+1)) :=
  {y | (1-c^2) * ‖hor y‖^2 + ((1-c^2) * |z y| - c)^2 = 1 ∧ c ≤ (1-c^2) * |z y|}

theorem mem_polarCylinder (hc : 0 < c) (h1 : c < 1) :
    x ∈ polarCylinder n c ↔ √(1-c^2) * ‖hor x‖ = 1 ∧ |z x| ≤ c * ‖x‖ := by
  have hd := sin_sq_pos hc h1
  have hs : √(1-c^2) * ‖hor x‖ = 1 ↔ (1-c^2) * ‖hor x‖^2 = 1 := by
    rw [← sq_eq_sq₀ (by positivity) zero_le_one,mul_pow,Real.sq_sqrt hd.le,one_pow]
  rw [hs]
  refine and_congr_right fun he => ?_
  have hi : ((1-c^2)*|z x|)^2 - c^2 = (1-c^2) * (|z x|^2 - (c*‖x‖)^2) := by
    rw [hor_sq] at he
    rw [mul_pow,sq_abs]
    linear_combination c^2 * he
  rw [← sq_le_sq₀ (by positivity) hc.le, ← sq_le_sq₀ (abs_nonneg (z x)) (show 0 ≤ c * ‖x‖ by positivity),
    ← sub_nonpos,hi]
  constructor
  · intro h
    by_contra! h'
    exact h.not_gt (mul_pos hd (sub_pos.mpr h'))
  · exact fun h => mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h)

theorem mem_polarEnds (hc : 0 < c) (h1 : c < 1) :
    x ∈ polarEnds n c ↔ ‖x‖ - c * |z x| = 1 ∧ c * ‖x‖ ≤ |z x| := by
  have hd := sin_sq_pos hc h1
  have hi : (1-c^2) * ‖hor x‖^2 + ((1-c^2) * |z x| - c)^2 - 1 =
      (1-c^2) * (‖x‖^2 - (1+c*|z x|)^2) := by
    rw [hor_sq, ← sq_abs (z x)]
    ring
  change _ ∧ _ ↔ _
  rw [← sub_eq_zero,hi,mul_eq_zero_iff_left hd.ne',sub_eq_zero,
    sq_eq_sq₀ (norm_nonneg _) (by positivity),sub_eq_iff_eq_add]
  refine and_congr_right fun he => ?_
  rw [he]
  constructor <;> intro h <;> linarith only [h]

/-- The polar boundary consists of the cylinder and the two spheroidal caps. -/
theorem frontier_polarLens (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    frontier (polarLens n hc h1 : Set (E (n+1))) =
      polarCylinder n c ∪ polarEnds n c := by
  ext x
  have hh := (lens n hc h1).zero_mem_interior_polarBody (lens_center n hc h1)
  rw [← gauge_eq_one_iff_mem_frontier (polarLens n hc h1).convex
    (mem_interior_iff_mem_nhds.mp hh),polarLens,ConvexBody.gauge_polarBody_eq_innerSupportFun,
    support_lens,mem_union,mem_polarCylinder hc h1,mem_polarEnds hc h1,height]
  rcases lt_trichotomy (c * ‖x‖) |z x| with ht|ht|ht
  · simp only [ite_eq_left ht,ht.le,ht.not_ge,and_true,and_false,false_or]
  · have he : √(1-c^2) * ‖hor x‖ = ‖x‖ - c * |z x| := by
      have hp : 0 ≤ ‖x‖ - c * |z x| := by
        rw [← ht]
        nlinarith only [mul_nonneg (sin_sq_pos hc h1).le (norm_nonneg x)]
      apply (sq_eq_sq₀ (by positivity) hp).mp
      rw [mul_pow,Real.sq_sqrt (sin_sq_pos hc h1).le,hor_sq,← sq_abs (z x),← ht]
      ring
    simp only [ite_eq_right ht.ge.not_gt,ht.ge,ht.le,and_true,he,or_self]
  · simp only [ite_eq_right ht.not_gt,ht.le,ht.not_ge,and_true,and_false,or_false]

end CapillaryBS
