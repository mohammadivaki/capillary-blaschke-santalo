import CapillaryBS.ExampleOneRim
import CapillaryBS.ExampleOneVolume

/-! # The capillary support points and the volume after dilation -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.ExampleOne
open CapillaryBS.Dual CapillaryBS.Oblique CapillaryLp.Steiner
variable {n : ℕ} {θ b c t l H r : ℝ} {x y u : E (n+1)}

theorem horizontal_symmetry (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) (hz : z x = z y)
    (he : ∀ i : Fin n, |x i.castSucc| = |y i.castSucc|) :
    x ∈ body n c b ↔ y ∈ body n c b := by
  refine body_abs c b hz ?_ (low_le n hc hb)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold z at hz
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc,Real.norm_eq_abs,he,hz]

theorem support_point (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) (hu : u ∈ arc n c) :
    ∃ x ∈ sheet n c b, normal c b x = u ∧ ⟪x,u⟫ = h c b u := by
  have hh := low_le n hc hb
  obtain ⟨t,ht,ht'⟩ : ∃ t ∈ Icc (low c b) (b^n),
      t * z u = max (low c b * z u) (b^n * z u) := by
    rcases le_total (low c b * z u) (b^n * z u) with hm|hm
    · exact ⟨_,right_mem_Icc.mpr hh,(max_eq_right hm).symm⟩
    · exact ⟨_,left_mem_Icc.mpr hh,(max_eq_left hm).symm⟩
  have hp : 0 < b := by linarith
  have hm : t • axial n ∈ Convex.supportFaceSet
      (spine n (low c b) (b^n) : Set (E (n+1))) (b⁻¹ • u) := by
    refine ⟨(mem_spine hh).mpr ⟨t,ht,rfl⟩,fun p hp' => ?_⟩
    obtain ⟨s,hs,rfl⟩ := (mem_spine hh).mp hp'
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,
      real_inner_smul_left,ax_inner,ht']
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hp).le
    rcases le_total 0 (z u) with hz|hz
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hs.2 hz)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right hs.1 hz)
  obtain ⟨hx,hx'⟩ := support_at hc hb hu ht
  refine ⟨_,⟨(mem_frontier_capsule (inv_pos.mpr hp)).mpr ?_,hx.2⟩,?_,?_⟩
  · rw [gap_add hm,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,hu.1,mul_one]
  · rw [normal,gap_add hm,smul_inv_smul₀ hp.ne']
  · rw [hx',ht',h]

theorem sheet_supports (n : ℕ) (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) :
    Supports c (sheet n c b) (h c b) := by
  intro u hu
  obtain ⟨x,hx,_,he⟩ := support_point hc hb hu
  refine ⟨⟨x,hx,he⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (supports n hc hb u hu).2 ⟨y,(normal_outward hb hy).1,rfl⟩

theorem dilate_lower (n : ℕ) (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) :
    CapillaryLp.ballVol n 1 * (b^(n+1)+c) ≤ volume.real (b • body n c b) := by
  have hp : 0 < b := by linarith
  rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume hp.le,
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (volume_lower n hc hb) (by positivity))
  exact le_of_eq (by field_simp)

end CapillaryBS.ExampleOne
