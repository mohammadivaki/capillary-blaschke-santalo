import CapillaryBS.ObliqueBase
import CapillaryBS.Statement
import CapillaryLp.Exposed
import CapillaryLp.DiskIntegral

/-! # Example 1. The cylinder with rounded ends -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.ExampleOne
open CapillaryBS.Dual CapillaryBS.Oblique CapillaryLp.Steiner
variable {n : ℕ} {θ b c t l H r : ℝ} {x y u : E (n+1)}

/-- The lower centre has height -cos θ / λ. We write b for λ. -/
def low (c b : ℝ) := -c / b

def spine (n : ℕ) (l H : ℝ) : ConvexBody (E (n+1)) where
  carrier := (fun t : ℝ => t • axial n) '' Icc l (max l H)
  convex' := (convex_Icc l (max l H)).linear_image (LinearMap.toSpanSingleton ℝ _ (axial n))
  isCompact' := isCompact_Icc.image (continuous_id.smul continuous_const)
  nonempty' := ⟨_,l,left_mem_Icc.mpr (le_max_left _ _),rfl⟩

theorem mem_spine (hl : l ≤ H) :
    x ∈ spine n l H ↔ ∃ t ∈ Icc l H, t • axial n = x := by
  change x ∈ (fun t : ℝ => t • axial n) '' Icc l (max l H) ↔ _
  rw [max_eq_right hl]
  rfl

def capsule (n : ℕ) (r l H : ℝ) :=
  (spine n l H : Set (E (n+1))) + closedBall (0:E (n+1)) r

def body (n : ℕ) (c b : ℝ) :=
  capsule n b⁻¹ (low c b) (b^n) ∩ {x | 0 ≤ z x}

theorem mem_capsule (hl : l ≤ H) :
    x ∈ capsule n r l H ↔ ∃ t ∈ Icc l H, ‖x - t • axial n‖ ≤ r := by
  constructor
  · rintro ⟨p,hp,q,hq,rfl⟩
    obtain ⟨t,ht,rfl⟩ := (mem_spine hl).mp hp
    exact ⟨t,ht,by simpa using hq⟩
  · rintro ⟨t,ht,hq⟩
    exact ⟨_,(mem_spine hl).mpr ⟨t,ht,rfl⟩,_,mem_closedBall_zero_iff.mpr hq,
      add_sub_cancel _ _⟩

theorem body_compact (n : ℕ) (c b : ℝ) : IsCompact (body n c b) :=
  ((spine n (low c b) (b^n)).isCompact.add (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (Fin.last n)).continuous)

theorem body_convex (n : ℕ) (c b : ℝ) : Convex ℝ (body n c b) := by
  refine ((spine n (low c b) (b^n)).convex.add (convex_closedBall _ _)).inter ?_
  exact convex_halfSpace_ge (f:=z (n:=n)) ⟨z_add,z_smul⟩ 0

theorem low_pos (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) : 0 < low c b :=
  div_pos (neg_pos.mpr hc.2) (by linarith)

theorem low_le (n : ℕ) (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) : low c b ≤ b ^ n := by
  apply le_trans _ (one_le_pow₀ (by linarith : 1 ≤ b))
  exact (div_le_iff₀ (by linarith : 0 < b)).mpr (by linarith [hc.1])

theorem body_nonempty (n : ℕ) (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) :
    (body n c b).Nonempty := by
  have hh := low_le n hc hb
  refine ⟨low c b • axial n,(mem_capsule hh).mpr ⟨_,left_mem_Icc.mpr hh,?_⟩,?_⟩
  · simpa using inv_nonneg.mpr (by linarith : 0 ≤ b)
  · simpa only [mem_ofPred_eq,z_smul,axis_z,mul_one] using (low_pos hc hb).le

theorem radial_sq (x : E (n+1)) (t : ℝ) :
    ‖x - t • axial n‖ ^ 2 = ‖x‖^2 - z x ^ 2 + (z x - t)^2 := by
  rw [norm_sub_sq_real,norm_ax_sq,real_inner_smul_right,inner_ax]
  ring

theorem body_abs (c b : ℝ) (hz : z x = z y) (hn : ‖x‖ = ‖y‖)
    (hl : low c b ≤ b^n) : x ∈ body n c b ↔ y ∈ body n c b := by
  have he (t : ℝ) : ‖x - t • axial n‖ = ‖y - t • axial n‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [radial_sq,radial_sq,hz,hn]
  simp only [body,mem_inter_iff,mem_capsule hl,he,mem_ofPred_eq,hz]

end CapillaryBS.ExampleOne
