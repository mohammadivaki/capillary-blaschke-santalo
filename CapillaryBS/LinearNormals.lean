import CapillaryBS.LinearBridge
import CapillaryLp.AngleRange

/-! # The capillary normal at the image of a point on the contact line -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

variable {a q d : E (n+1)} {K L : Solid (n+1)}

theorem diag_selfAdjoint (a q d : E (n+1)) :
    ⟪diag a q, d⟫ = ⟪q, diag a d⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,diag_apply,Real.inner_apply,Real.inner_apply]
  ring

theorem diag_vertical (a : E (n+1)) :
    diag a (vertical n) = z a • vertical n := by
  ext i
  cases i using Fin.lastCases with
  | last => simp [diag_apply,z]
  | cast j =>
    simp [diag_apply,vertical_last,CapillaryLp.e,EuclideanSpace.single,Fin.castSucc_ne_last]

theorem diag_normals (he : (L : Set (E (n+1))) = diag a '' (K : Set (E (n+1))))
    (hq : q ∈ K) :
    d ∈ supportingNormals L (diag a q) ↔ diag a d ∈ supportingNormals K q := by
  constructor
  · intro h
    refine ⟨hq, fun p hp => ?_⟩
    rw [← diag_selfAdjoint,← diag_selfAdjoint]
    exact h.2 _ (show diag a p ∈ (L:Set _) from he.symm ▸ mem_image_of_mem _ hp)
  · intro h
    refine ⟨show diag a q ∈ (L:Set _) from he.symm ▸ mem_image_of_mem _ hq,fun p hp => ?_⟩
    change p ∈ (L : Set (E (n+1))) at hp
    rw [he] at hp
    obtain ⟨p,hp,rfl⟩ := hp
    rw [diag_selfAdjoint,diag_selfAdjoint]
    exact h.2 _ hp

theorem boundary_direction (hθ : Acute θ) (x : E n) :
    z (direction x) = Real.cos θ ↔ ‖x‖ = Real.tan θ := by
  rw [z, ← height_last,direction_vertical, ← Real.inv_sqrt_one_add_tan_sq hθ.cos_pos,
    inv_inj, ← sq_eq_sq₀ (w_pos x).le (Real.sqrt_nonneg _),w_sq,Real.sq_sqrt (by positivity),
    add_right_inj,sq_eq_sq₀ (norm_nonneg _) hθ.tan_pos.le]

theorem at_rim (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hd : d ∈ supportingNormals (solid R u) q) (hz : 0 < z d) (hq : z q = 0) :
    ∃ x : E n, ‖x‖ = R ∧ q = position u x ∧
      ∃ s t : ℝ, 0 < s ∧ 0 ≤ t ∧ d = s • direction x - t • vertical n := by
  rcases normal_cases hR d with ⟨b,hb,rfl⟩|⟨y,hy,s,t,hs,ht,hr,rfl⟩
  · rw [z,← height_last,real_inner_smul_left,inner_neg_left,
      real_inner_self_eq_norm_sq,vertical_unit,one_pow,mul_neg_one] at hz
    exact (hz.not_ge (neg_nonpos.mpr hb)).elim
  have he := tilted_exposed hn hR hu hy hs ht hr hd
  refine ⟨y,?_,he,s,t,hs,ht,rfl⟩
  rw [he,z,← height_last,position_vertical] at hq
  exact (mem_disk.mp hy).eq_or_lt.resolve_right (fun h => (hu.height_pos hn h).ne' hq)

theorem no_vertical_term (hθ : Acute θ) (hd : ‖d‖ = 1) (hz : z d = Real.cos θ)
    {s t l m a : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hm : 0 ≤ m) (ha : 0 < a)
    (h : d = s • (l • d - m • vertical n) - t • (a • vertical n)) :
    t = 0 := by
  have h1 := congrArg (fun r => ⟪r,d⟫) h
  have h2 := congrArg (fun r => ⟪r,vertical n⟫) h
  have hz' : ⟪d,vertical n⟫ = Real.cos θ := (height_last d).trans hz
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hd,vertical_unit,
    one_pow,real_inner_comm d (vertical n),hz'] at h1 h2
  have he : (s * m + t * a) * (1 - Real.cos θ ^ 2) = 0 := by
    linear_combination h2 - Real.cos θ * h1
  have hp : 0 < 1 - Real.cos θ ^ 2 := by
    nlinarith [(Wide.of_acute hθ).upper,hθ.cos_pos]
  have he' := (mul_eq_zero.mp he).resolve_right hp.ne'
  exact (mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg (mul_nonneg hs.le hm)
    (mul_nonneg ht ha.le)).mp he').2).resolve_right ha.ne'

end CapillaryBS.Linear
