import CapillaryBS.Body
/-! # Splitting an unconditional integral into orthants -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

def refl (i : Fin d) : E d →L[ℝ] E d :=
  diag (WithLp.toLp 2 fun j => if j = i then -1 else 1)

theorem refl_apply (i j : Fin d) (x : E d) :
    refl i x j = if j = i then -x j else x j := by
  rw [refl,diag_apply]
  split <;> simp_all

theorem refl_abs (i : Fin d) (x : E d) (j : Fin d) : |refl i x j| = |x j| := by
  rw [refl_apply]
  split <;> simp

theorem refl_preserving (i : Fin d) : MeasurePreserving (refl i) volume volume := by
  have hd : |(refl i).toLinearMap.det| = 1 := by
    change |(refl i).det| = 1
    rw [refl,diag_det,Finset.abs_prod]
    exact Finset.prod_eq_one fun j _ => by by_cases h : j = i <;> simp [h]
  refine ⟨(refl i).continuous.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (refl i).continuous.measurable hs]
  have hn : (refl i).toLinearMap.det ≠ 0 := abs_ne_zero.mp (by rw [hd]; norm_num)
  exact (volume.addHaar_preimage_linearMap hn s).trans (by simp [abs_inv,hd])

theorem ae_coord (i : Fin d) : ∀ᵐ x : E d ∂volume, x i ≠ 0 := by
  let L : E d →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap
  have hL : LinearMap.ker L ≠ ⊤ := by
    intro h
    have H : ex (0:E d) ∈ LinearMap.ker L := h.symm ▸ Submodule.mem_top
    exact (ex_pos 0 i).ne' (LinearMap.mem_ker.mp H)
  simp only [ae_iff,not_not]
  exact volume.addHaar_submodule _ hL

def quadrant (s : Finset (Fin d)) : Set (E d) := {x | ∀ i ∈ s, 0 < x i}

theorem quadrant_meas (s : Finset (Fin d)) : MeasurableSet (quadrant s) :=
  by
    have e : quadrant s = ⋂ i ∈ s, {x : E d | 0 < x i} := by ext; simp [quadrant]
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (EuclideanSpace.proj i).continuous.measurable

theorem split_coord {f : E d → ℝ≥0∞} (hf : Measurable f) {i : Fin d}
    (hi : ∀ x, f (refl i x) = f x) :
    (∫⁻ x, f x) = 2 * ∫⁻ x in {x : E d | 0 < x i}, f x := by
  let A := {x : E d | 0 < x i}
  have hm : MeasurableSet A := measurableSet_lt measurable_const
    (EuclideanSpace.proj i).continuous.measurable
  have he := (refl_preserving i).lintegral_comp (hf.indicator hm)
  rw [two_mul,← lintegral_indicator hm]
  calc
    _ = ∫⁻ x, (A.indicator f x + A.indicator f (refl i x)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_coord i] with x hx
      simp only [A,Set.indicator,mem_ofPred_eq,refl_apply,ite_true]
      rcases lt_or_gt_of_ne hx with h|h
      · simp [h,not_lt.mpr h.le,hi]
      · simp [h,not_lt.mpr h.le]
    _ = _ := by rw [lintegral_add_left (hf.indicator hm),he]

theorem split_orthant {f : E d → ℝ≥0∞} (hf : Measurable f) (s : Finset (Fin d))
    (hs : ∀ i ∈ s, ∀ x, f (refl i x) = f x) :
    (∫⁻ x, f x) = 2^s.card * ∫⁻ x in quadrant s, f x := by
  induction s using Finset.induction_on with
  | empty => simp [quadrant]
  | @insert i s hi ih =>
    have hm := quadrant_meas s
    have he : ∀ x, (quadrant s).indicator f (refl i x) = (quadrant s).indicator f x := by
      intro x
      have hh : refl i x ∈ quadrant s ↔ x ∈ quadrant s := by
        unfold quadrant
        simp only [mem_ofPred_eq]
        exact forall_congr' fun j => forall_congr' fun hj => by
          rw [refl_apply,ite_eq_right (show j ≠ i by rintro rfl; contradiction)]
      by_cases hx : x ∈ quadrant s
      · rw [indicator_of_mem hx,indicator_of_mem (hh.mpr hx),hs i (Finset.mem_insert_self _ _)]
      · rw [indicator_of_notMem hx,indicator_of_notMem (mt hh.mp hx)]
    have H := split_coord (hf.indicator hm) he
    rw [lintegral_indicator hm,setLIntegral_indicator hm] at H
    have e : quadrant (insert i s) = quadrant s ∩ {x : E d | 0 < x i} := by
      ext x
      simp [quadrant,and_comm]
    rw [ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)),H,Finset.card_insert_of_notMem hi,
      pow_succ,mul_assoc,e]

theorem split_real {f : E d → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (s : Finset (Fin d)) (hs : ∀ i ∈ s, ∀ x, f (refl i x) = f x) :
    (∫ x, f x) = 2^s.card * ∫ x in quadrant s, f x := by
  have H := split_orthant hf.ennreal_ofReal s (fun i hi x => congrArg ENNReal.ofReal (hs i hi x))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable,
    H,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat]

end CapillaryBS
