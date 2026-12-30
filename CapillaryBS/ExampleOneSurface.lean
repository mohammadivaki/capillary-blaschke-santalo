import CapillaryBS.ExampleOneRegular

/-! # The free boundary and its outer unit normal -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.ExampleOne
open CapillaryBS.Dual CapillaryBS.Oblique CapillaryLp.Steiner
variable {n : ℕ} {θ b c t l H r : ℝ} {x y u : E (n+1)}

def sheet (n : ℕ) (c b : ℝ) :=
  frontier (capsule n b⁻¹ (low c b) (b^n)) ∩ {x | 0 ≤ z x}

def normal (c b : ℝ) (x : E (n+1)) :=
  b • gap (spine n (low c b) (b^n)) x

theorem mem_capsule_gap :
    x ∈ capsule n r l H ↔ ‖gap (spine n l H) x‖ ≤ r := by
  constructor
  · rintro ⟨p,hp,q,hq,rfl⟩
    exact (gap_le hp _).trans (by simpa using hq)
  · intro hx
    refine ⟨_,foot_mem (spine n l H) x,_,mem_closedBall_zero_iff.mpr hx,?_⟩
    simp [gap]

theorem capsule_closed (n : ℕ) (r l H : ℝ) : IsClosed (capsule n r l H) :=
  ((spine n l H).isCompact.add (isCompact_closedBall _ _)).isClosed

theorem mem_frontier_capsule (hr : 0 < r) :
    x ∈ frontier (capsule n r l H) ↔ ‖gap (spine n l H) x‖ = r := by
  let K := spine n l H
  rw [(capsule_closed n r l H).frontier_eq,Set.mem_sdiff,mem_capsule_gap]
  constructor
  · rintro ⟨hm,hi⟩
    refine hm.eq_or_lt.resolve_right fun he => hi ?_
    have ho := isOpen_lt (gap_cont K).norm (continuous_const (y:=r))
    exact interior_maximal (fun _ hy => mem_capsule_gap.mpr (le_of_lt hy)) ho he
  · intro hh
    refine ⟨hh.le,fun hi => ?_⟩
    have hm : IsLocalMax (energy K) x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((mem_capsule_gap.mp hy).trans_eq hh.symm) 2)
        (by norm_num)
    have hz := hm.hasFDerivAt_eq_zero (energy_gradient K x).hasFDerivAt
    have he := (InnerProductSpace.toDual ℝ _).injective (hz.trans (map_zero _).symm)
    exact (norm_pos_iff.mp (hh.trans_gt hr)) he

theorem sheet_frontier (hx : 0 < z x) :
    x ∈ sheet n c b ↔ x ∈ frontier (body n c b) := by
  have hh : x ∈ interior {x : E (n+1) | 0 ≤ z x} :=
    interior_maximal (fun _ hy => le_of_lt hy)
      (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous) hx
  rw [sheet,(capsule_closed _ _ _ _).frontier_eq,(body_compact n c b).isClosed.frontier_eq,
    body,interior_inter]
  simp only [Set.mem_sdiff,mem_inter_iff,hh,and_true]
  tauto

theorem sheet_level (hb : 1 ≤ b) :
    x ∈ sheet n c b ↔ energy (spine n (low c b) (b^n)) x = (b⁻¹)^2/2 ∧ 0 ≤ z x := by
  have hr : 0 < b⁻¹ := inv_pos.mpr (by linarith)
  rw [sheet,mem_inter_iff,mem_frontier_capsule hr,energy,div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0),
    sq_eq_sq₀ (norm_nonneg _) hr.le]
  rfl

theorem sheet_regular (hb : 1 ≤ b) (hx : x ∈ sheet n c b) :
    gradient (energy (spine n (low c b) (b^n))) x ≠ 0 := by
  rw [(energy_gradient _ x).gradient,← norm_pos_iff]
  have hr : 0 < b⁻¹ := inv_pos.mpr (by linarith)
  exact ((mem_frontier_capsule hr).mp hx.1).trans_gt hr

theorem normal_unit (hb : 1 ≤ b) (hx : x ∈ sheet n c b) : ‖normal c b x‖ = 1 := by
  have hp : 0 < b := by linarith
  rw [normal,norm_smul,Real.norm_of_nonneg hp.le,(mem_frontier_capsule (inv_pos.mpr hp)).mp hx.1,
    mul_inv_cancel₀ hp.ne']

theorem normal_outward (hb : 1 ≤ b) (hx : x ∈ sheet n c b) :
    x ∈ Convex.supportFaceSet (body n c b) (normal c b x) := by
  let K := spine n (low c b) (b^n)
  have he : ‖gap K x‖ = b⁻¹ := (mem_frontier_capsule (inv_pos.mpr (by linarith))).mp hx.1
  refine ⟨⟨(capsule_closed _ _ _ _).frontier_subset hx.1,hx.2⟩,fun y hy => ?_⟩
  have hi := normal_ineq K x y
  rw [inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq] at hi
  have hh := (real_inner_le_norm (gap K x) (gap K y)).trans
    (mul_le_mul_of_nonneg_left ((mem_capsule_gap.mp hy.1).trans_eq he.symm) (norm_nonneg _))
  rw [normal,real_inner_smul_right,real_inner_smul_right,real_inner_comm _ y,real_inner_comm _ x]
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ b)
  change ⟪gap K x, y⟫ ≤ ⟪gap K x, x⟫
  linarith only [hi,hh]

end CapillaryBS.ExampleOne
