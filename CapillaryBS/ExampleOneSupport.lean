import CapillaryBS.ExampleOneBase

/-! # The capillary support function on the lower normal directions -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.ExampleOne
open CapillaryBS.Dual CapillaryBS.Oblique CapillaryLp.Steiner
variable {n : ℕ} {θ b c t l H r : ℝ} {x y u : E (n+1)}

def h (c b : ℝ) (u : E (n+1)) :=
  b⁻¹ + max (low c b * z u) (b^n * z u)

theorem h_cont (n : ℕ) (c b : ℝ) : Continuous (h (n:=n) c b) := by
  have hz : Continuous (z : E (n+1) → ℝ) := (EuclideanSpace.proj (Fin.last n)).continuous
  exact continuous_const.add ((continuous_const.mul hz).max (continuous_const.mul hz))

theorem h_pos (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) (hu : u ∈ arc n c) :
    0 < h c b u := by
  have hb' : 0 < b := by linarith
  calc
    0 < ell c u / b := div_pos (ell_pos hc hu) hb'
    _ = b⁻¹ + low c b * z u := by unfold low ell; ring
    _ ≤ _ := add_le_add_right (le_max_left _ _) _

theorem support_at (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) (hu : u ∈ arc n c)
    (ht : t ∈ Icc (low c b) (b^n)) :
    t • axial n + b⁻¹ • u ∈ body n c b ∧
      ⟪t • axial n + b⁻¹ • u, u⟫ = b⁻¹ + t * z u := by
  have hb' : 0 < b := by linarith
  have hp := inv_pos.mpr hb'
  refine ⟨⟨(mem_capsule (low_le n hc hb)).mpr ⟨t,ht,?_⟩,?_⟩,?_⟩
  · rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le,hu.1,mul_one]
  · change 0 ≤ z _
    rw [z_add,z_smul,z_smul,axis_z,mul_one]
    have hl := ht.1
    unfold low at hl
    rw [div_eq_mul_inv] at hl
    linarith only [hl,mul_le_mul_of_nonneg_left hu.2 hp.le]
  · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,ax_inner,
      real_inner_self_eq_norm_sq,hu.1,one_pow,mul_one,add_comm]

theorem supports (n : ℕ) (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) :
    Supports c (body n c b) (h c b) := by
  have hm := low_le n hc hb
  intro u hu
  constructor
  · by_cases hz : 0 ≤ z u
    · have hq := support_at hc hb hu (right_mem_Icc.mpr hm)
      rw [h,max_eq_right (mul_le_mul_of_nonneg_right hm hz)]
      exact ⟨_,hq.1,hq.2⟩
    · have hq := support_at hc hb hu (left_mem_Icc.mpr hm)
      rw [h,max_eq_left (mul_le_mul_of_nonpos_right hm (le_of_not_ge hz))]
      exact ⟨_,hq.1,hq.2⟩
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨t,ht,hq'⟩ := (mem_capsule hm).mp hq.1
    have hl := (real_inner_le_norm (q-t • axial n) u)
    rw [inner_sub_left,real_inner_smul_left,ax_inner,hu.1,mul_one] at hl
    have ht' : t * z u ≤ max (low c b * z u) (b^n * z u) := by
      rcases le_total 0 (z u) with hz|hz
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_right ht.2 hz)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_right ht.1 hz)
    exact (sub_le_iff_le_add.mp (hl.trans hq')).trans (add_le_add_right ht' _)

/-- In ordinary normal coordinates the patch Dθ has c ≤ uₙ ≤ c/2. -/
def patch (n : ℕ) (c : ℝ) := {u : E (n+1) | u ∈ arc n c ∧ z u ≤ c/2}

theorem patch_support (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) (hu : u ∈ patch n c) :
    h c b u = ell c u / b := by
  have hz : z u ≤ 0 := by linarith [hu.2,hc.2]
  rw [h,max_eq_left (mul_le_mul_of_nonpos_right (low_le n hc hb) hz)]
  unfold low ell
  ring

end CapillaryBS.ExampleOne
