import CapillaryBS.LinearInput

/-! # Differentiation on the fixed disk and the second derivative test -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

theorem integral_deriv {F G : ℝ → E n → ℝ} {a : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 a)
    (hF : ContinuousOn F.uncurry (s ×ˢ disk n R))
    (hG : ContinuousOn G.uncurry (s ×ˢ disk n R))
    (h : ∀ t ∈ s, ∀ x ∈ disk n R, HasDerivAt (fun r => F r x) (G t x) t) :
    HasDerivAt (fun t => ∫ x in disk n R, F t x) (∫ x in disk n R, G a x) a := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have hc := (isCompact_closedBall a r).prod (disk_compact n R)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (hG.mono (prod_mono hsub (Subset.refl _)))
  have slice {H : ℝ → E n → ℝ} (hH : ContinuousOn H.uncurry (s ×ˢ disk n R))
      {t : ℝ} (ht : t ∈ s) : IntegrableOn (H t) (disk n R) :=
    (hH.comp (f := fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)).integrableOn_compact (disk_compact n R)
  have hc' : IntegrableOn (fun _ : E n => C) (disk n R) :=
    continuousOn_const.integrableOn_compact (disk_compact n R)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (closedBall_mem_nhds a hr) ?_ (slice hF (mem_of_mem_nhds hs))
    (slice hG (mem_of_mem_nhds hs)).aestronglyMeasurable ?_ hc' ?_).2
  · filter_upwards [hs] with t ht using (slice hF ht).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact fun t ht => hC (t,x) ⟨ht,hx⟩
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact fun t ht => h t (hsub ht) x hx

theorem second_nonpos {F G : ℝ → ℝ} {d : ℝ} (hm : IsLocalMax F 0)
    (hF : ∀ᶠ t in 𝓝 0, HasDerivAt F (G t) t) (hG : HasDerivAt G d 0) : d ≤ 0 := by
  have h0 := hm.hasDerivAt_eq_zero hF.self_of_nhds
  by_contra! hpos
  have h₁ := hG.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < G t := by
    filter_upwards [h₁,self_mem_nhdsWithin] with t ht ht'
    have htp : 0 < t := ht'
    simp only [zero_add,h0,sub_zero,smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_pos.mpr htp).le
  obtain ⟨a,ha,hA⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₂
  have h₃ : ∀ᶠ t in 𝓝 (0:ℝ), F t ≤ F 0 := hm
  obtain ⟨b,hb,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hF.and h₃)
  have hmin := lt_min ha hb
  have hb' (x : ℝ) (hx : x ∈ Icc 0 (min a b)) : x ∈ closedBall (0:ℝ) b := by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact hx.2.trans (min_le_right _ _)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F G hmin
    (fun x hx => (hB (hb' x hx)).1.continuousAt.continuousWithinAt)
    (fun x hx => (hB (hb' x (Ioo_subset_Icc_self hx))).1)
  have hgc : 0 < G c := hA ⟨hc.1,hc.2.trans_le (min_le_left _ _)⟩
  rw [he] at hgc
  exact hgc.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hB (hb' _ (right_mem_Icc.mpr hmin.le))).2) (sub_nonneg.mpr hmin.le))

end CapillaryBS.Linear
