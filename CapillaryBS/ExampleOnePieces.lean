import CapillaryBS.ExampleOneBase
import CapillaryLp.StandardFrame
import CapillaryLp.EuclideanParallel

/-! # The three pieces in the definition of the body on p. 12 -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.ExampleOne
open CapillaryBS.Dual CapillaryBS.Oblique CapillaryLp.Steiner
variable {n : ℕ} {θ b c t l H r : ℝ} {x y u : E (n+1)}

open CapillaryLp

def cylinder (n : ℕ) (r l H : ℝ) :=
  ambient n '' (disk n r ×ˢ Icc l H)

theorem cylinder_iff :
    x ∈ cylinder n r l H ↔ z x ∈ Icc l H ∧ ‖x - z x • axial n‖ ≤ r := by
  obtain ⟨⟨p,t⟩,rfl⟩ := (ambient n).surjective x
  have he : z (ambient n (p,t)) = t := ambient_last _
  have hn : ‖ambient n (p,t) - t • axial n‖ = ‖p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [radial_sq,he,ambient_norm_sq]
    simp
  rw [cylinder,ambient_mem_image,he,hn]
  exact and_comm.trans (and_congr_right (fun _ => mem_disk))

theorem cylinder_subset (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) :
    cylinder n b⁻¹ (low c b) (b^n) ⊆ body n c b := by
  intro x hx
  obtain ⟨hz,hm⟩ := cylinder_iff.mp hx
  exact ⟨(mem_capsule (low_le n hc hb)).mpr ⟨_,hz,hm⟩, (low_pos hc hb).le.trans hz.1⟩

theorem top_nonneg (hb : 1 ≤ b) (hx : ‖x - b^n • axial n‖ ≤ b⁻¹) : 0 ≤ z x := by
  have hh := (abs_le.mp ((z_abs _).trans hx)).1
  rw [z_sub,z_smul,axis_z,mul_one] at hh
  have hb' : 1 ≤ b := by linarith
  linarith only [hh,one_le_pow₀ (n:=n) hb',inv_le_one_of_one_le₀ hb']

theorem top_below_ground (n : ℕ) (hb : 0 < b) (hb' : b < 1) :
    ∃ x ∈ closedBall (b^n • axial n) b⁻¹, z x < 0 := by
  refine ⟨b^n • axial n - b⁻¹ • axial n,?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,
      norm_smul,axis_norm,Real.norm_of_nonneg (inv_nonneg.mpr hb.le),mul_one]
  · rw [z_sub,z_smul,z_smul,axis_z,mul_one,mul_one,sub_neg]
    exact (pow_le_one₀ hb.le hb'.le).trans_lt ((one_lt_inv₀ hb).mpr hb')

theorem pieces (n : ℕ) (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) :
    body n c b =
      {x | 0 ≤ z x ∧ ‖x - low c b • axial n‖ ≤ b⁻¹ ∧ z x ≤ low c b} ∪
      cylinder n b⁻¹ (low c b) (b^n) ∪ closedBall (b^n • axial n) b⁻¹ := by
  have hm := low_le n hc hb
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,ht'⟩ := (mem_capsule hm).mp hx.1
    have hu (s : ℝ) (hs : (z x - s)^2 ≤ (z x - t)^2) : ‖x - s • axial n‖ ≤ b⁻¹ := by
      refine le_trans ?_ ht'
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),radial_sq,radial_sq]
      exact add_le_add_right hs _
    rcases le_total (z x) (low c b) with hz|hz
    · exact Or.inl (Or.inl ⟨hx.2,hu _ (by nlinarith [ht.1]),hz⟩)
    rcases le_total (z x) (b^n) with hz'|hz'
    · exact Or.inl (Or.inr (cylinder_iff.mpr ⟨⟨hz,hz'⟩,hu _ (by simp [sq_nonneg])⟩))
    · right
      rw [mem_closedBall,dist_eq_norm]
      exact hu _ (by nlinarith [ht.2])
  · rintro ((⟨hg,hx,_⟩|hx)|hx)
    · exact ⟨(mem_capsule hm).mpr ⟨_,left_mem_Icc.mpr hm,hx⟩,hg⟩
    · exact cylinder_subset hc hb hx
    · rw [mem_closedBall,dist_eq_norm] at hx
      exact ⟨(mem_capsule hm).mpr ⟨_,right_mem_Icc.mpr hm,hx⟩,top_nonneg hb hx⟩

theorem outer_cylinder (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) :
    body n c b ⊆ cylinder n b⁻¹ 0 (b^n+b⁻¹) := by
  intro x hx
  obtain ⟨t,ht,ht'⟩ := (mem_capsule (low_le n hc hb)).mp hx.1
  refine cylinder_iff.mpr ⟨⟨hx.2,?_⟩,le_trans ?_ ht'⟩
  · have hh := (le_abs_self _).trans ((z_abs _).trans ht')
    rw [z_sub,z_smul,axis_z,mul_one] at hh
    linarith only [hh,ht.2]
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),radial_sq,radial_sq,sub_self]
    simp [sq_nonneg]

end CapillaryBS.ExampleOne
