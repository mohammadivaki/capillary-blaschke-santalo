import CapillaryBS.Model

/-! # The equality case of Corollary 2.5

If a point x above the ground lies outside the lens, the segment [0,x]
meets the spherical cap at t • x with 0 < t < 1. Its outer normal
contradicts the support bound on that cap.
-/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace CapillaryBS
open CapillaryBS.Dual
variable {n : ℕ} {c : ℝ} {K : ConvexBody (E (n+1))}

theorem mem_lens_of_support (hc : 0 < c) (h1 : c < 1)
    (he : ∀ u, ‖u‖ = 1 → c ≤ z u → K.innerSupportFun u = 1 - c*z u)
    {x : E (n+1)} (hx : x ∈ K) (hz : 0 ≤ z x) : x ∈ lens n hc h1 := by
  suffices hh : x ∈ unitCap c by
    rw [← lens_upper n hc h1] at hh
    exact hh.1
  refine ⟨hz,?_⟩
  by_contra! h
  let f (t : ℝ) := ‖t • x + c • axial n‖
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 < 1 := by simpa [f] using axis_lt n hc h1
  have h2 : 1 < f 1 := by simpa [f] using h
  obtain ⟨t,ht,hu⟩ := intermediate_value_Ioo zero_le_one hf.continuousOn ⟨h0,h2⟩
  let u := t • x + c • axial n
  change ‖u‖ = 1 at hu
  have hv : c ≤ z u := by
    rw [show u = t • x + c • axial n from rfl,z_add,z_smul,z_smul,axis_z,mul_one]
    exact le_add_of_nonneg_left (mul_nonneg ht.1.le hz)
  have heq : t * ⟪x,u⟫ + c * z u = 1 := by
    have H := real_inner_self_eq_norm_sq u
    rw [hu,one_pow] at H
    conv_lhs at H => lhs; unfold u
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,ax_inner] at H
    exact H
  have hp := Polar.weight_pos hc h1 hu
  have hm := (ConvexBody.inner_le_innerSupportFun u hx).trans_eq (he u hu hv)
  have hl := (mul_le_mul_of_nonneg_left hm ht.1.le).trans_lt
    (mul_lt_of_lt_one_left hp ht.2)
  linarith only [heq,hl]

theorem subset_lens_of_support (hc : 0 < c) (h1 : c < 1) (hs : Unconditional K)
    (he : ∀ u, ‖u‖ = 1 → c ≤ z u → K.innerSupportFun u = 1 - c*z u) :
    (K : Set (E (n+1))) ⊆ (lens n hc h1 : Set (E (n+1))) := by
  intro x hx
  rcases le_total 0 (z x) with h|h
  · exact mem_lens_of_support hc h1 he hx h
  have hn : -x ∈ K := hs.invariant x hx (-x) (by simp)
  have hh := mem_lens_of_support hc h1 he hn (by rw [z_neg]; linarith)
  exact (lens_unconditional n hc h1).invariant (-x) hh x (by simp)

theorem lens_unique (hc : 0 < c) (h1 : c < 1) (hs : Unconditional K)
    (hv : volume.real (K : Set (E (n+1))) = 2 * volume.real (unitCap (n:=n) c))
    (he : ∀ u, ‖u‖ = 1 → c ≤ z u → K.innerSupportFun u = 1 - c*z u) :
    K = lens n hc h1 := by
  let S := (lens n hc h1 : Set (E (n+1)))
  have hsub := subset_lens_of_support hc h1 hs he
  have hn : volume S ≠ ∞ := (lens n hc h1).isCompact.measure_ne_top
  have hdiff : volume (S \ (K : Set (E (n+1)))) = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top_of_subset sdiff_subset hn),
      measureReal_sdiff hsub K.isCompact.measurableSet hn,hv]
    exact sub_eq_zero.mpr (lens_volume n hc h1)
  have hi : interior S ⊆ (K : Set (E (n+1))) := by
    rw [← sdiff_eq_empty,← Set.not_nonempty_iff_eq_empty]
    intro hne
    have hp := (isOpen_interior.sdiff K.isCompact.isClosed).measure_pos volume hne
    exact (hp.trans_le (measure_mono (sdiff_subset_sdiff interior_subset subset_rfl))).ne hdiff.symm
  have heq : closure (interior S) = S := by
    have hcv : Convex ℝ S := (lens n hc h1).convex
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior ⟨0,lens_center n hc h1⟩]
    exact (lens n hc h1).isCompact.isClosed.closure_eq
  exact ConvexBody.ext (Subset.antisymm hsub
    (heq.ge.trans (closure_minimal hi K.isCompact.isClosed)))

end CapillaryBS
