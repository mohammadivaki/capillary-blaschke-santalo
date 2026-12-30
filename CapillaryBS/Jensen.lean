import CapillaryBS.JensenIntegral

/-! # Corollary 2.5. The power and logarithmic inequalities

In the equality cases the two support functions agree everywhere on
the closed cap. The final identification of the convex bodies uses the
volume normalization.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology CapillaryLp.Steiner CapillaryBS.Dual
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS.Jensen
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {u : E (n+1)} {h : E (n+1) → ℝ}

variable {α : ℝ} {K : ConvexBody (E (n+1))}

def entropy (c α : ℝ) (h : E (n+1) → ℝ) :=
  ∫ u, (h u / weight c u)^α * weight c u ∂surface c n

def logMoment (c : ℝ) (h : E (n+1) → ℝ) :=
  ∫ u, weight c u * log (h u) ∂surface c n

theorem entropy_model (hc : 0 < c) (h1 : c < 1) (α : ℝ) :
    entropy c α (weight (n:=n) c) = ∫ u, weight c u ∂surface c n := by
  apply integral_congr_ae
  filter_upwards [surface_ae_arc c n] with u hu
  rw [div_self (weight_pos hc h1 hu).ne',Real.one_rpow,one_mul]

theorem power_bound (hc : 0 < c) (h1 : c < 1)
    (hh : Continuous h) (hp : ∀ u ∈ arc c, 0 < h u)
    (hb : capIntegral c h ≤ volume.real (unitCap (n:=n) c))
    (hα : -(n+1:ℝ) < α) (hα' : α < 0) :
    entropy c α h ≤ entropy c α (weight (n:=n) c) ∧
    (entropy c α h = entropy c α (weight (n:=n) c) → EqOn h (weight c) (arc c)) := by
  rw [entropy_model hc h1]
  have hw := (weight_cont c n).continuousOn (s:=arc c)
  have he := hh.continuousOn.div hw (fun _ hu => (weight_pos hc h1 hu).ne')
  have hf := (he.rpow_const (p:=α) (fun u hu => Or.inl
    (div_pos (hp u hu) (weight_pos hc h1 hu)).ne')).mul hw
  exact integrated_jensen hc h1 hh hp hb hf hw (exponent_pos n hα')
    (fun u hu => jensen_pow (weight_pos hc h1 hu) (hp u hu) hα hα')

theorem log_bound (hc : 0 < c) (h1 : c < 1)
    (hh : Continuous h) (hp : ∀ u ∈ arc c, 0 < h u)
    (hb : capIntegral c h ≤ volume.real (unitCap (n:=n) c)) :
    logMoment c (weight (n:=n) c) ≤ logMoment c h ∧
    (logMoment c (weight (n:=n) c) = logMoment c h → EqOn h (weight c) (arc c)) := by
  have hw := (weight_cont c n).continuousOn (s:=arc c)
  have hf := hw.mul (hw.log (fun _ hu => (weight_pos hc h1 hu).ne'))
  have hg := hw.mul (hh.continuousOn.log (fun _ hu => (hp _ hu).ne'))
  exact integrated_jensen hc h1 hh hp hb hf hg (a:=1/(n+1:ℝ)) (by positivity)
    (fun u hu => jensen_log n (weight_pos hc h1 hu) (hp u hu))

theorem center (hc : 0 < c) (h1 : c < 1) (hs : Unconditional K)
    (hv : volume.real (K : Set (E (n+1))) = 2 * volume.real (unitCap (n:=n) c)) :
    (0:E (n+1)) ∈ interior (K:Set (E (n+1))) := by
  apply hs.center
  by_contra he
  have hh : (K:Set (E (n+1))) ⊆ frontier (K:Set (E (n+1))) :=
    fun x hx => ⟨subset_closure hx,fun hi => he ⟨x,hi⟩⟩
  have hK := measure_mono_null hh (K.convex.addHaar_frontier volume)
  rw [measureReal_def,hK,ENNReal.toReal_zero] at hv
  linarith only [hv,unitCap_volume_pos n hc h1]

theorem normalized_bound (hc : 0 < c) (h1 : c < 1) (hB : GeneralBound n c)
    (hs : Unconditional K)
    (hv : volume.real (K : Set (E (n+1))) = 2 * volume.real (unitCap (n:=n) c)) :
    capIntegral c K.innerSupportFun ≤ volume.real (unitCap (n:=n) c) := by
  have H := hB K (center hc h1 hs hv) hs
  rw [hv] at H
  apply le_of_mul_le_mul_left _ (unitCap_volume_pos n hc h1)
  linarith only [H]

theorem corollary_2_5 (hc : 0 < c) (h1 : c < 1) (hB : GeneralBound n c)
    (hs : Unconditional K)
    (hv : volume.real (K : Set (E (n+1))) = 2 * volume.real (unitCap (n:=n) c))
    (hα : -(n+1:ℝ) < α) (hα' : α < 0) :
    entropy c α K.innerSupportFun ≤ entropy c α (weight (n:=n) c) ∧
    logMoment c (weight (n:=n) c) ≤ logMoment c K.innerSupportFun ∧
    ((entropy c α K.innerSupportFun = entropy c α (weight (n:=n) c) ∨
      logMoment c K.innerSupportFun = logMoment c (weight (n:=n) c)) →
      ∀ u, ‖u‖ = 1 → c ≤ z u → K.innerSupportFun u = 1-c*z u) := by
  have h0 := center hc h1 hs hv
  have hb := normalized_bound hc h1 hB hs hv
  have hp : ∀ u ∈ arc (n:=n) c, 0 < K.innerSupportFun u := fun u hu =>
    support_pos h0 (norm_pos_iff.mp (by rw [hu.1]; norm_num))
  have he := power_bound hc h1 (support_cont h0) hp hb hα hα'
  have hl := log_bound hc h1 (support_cont h0) hp hb
  refine ⟨he.1,hl.1,?_⟩
  rintro (heq|heq) u hu hz
  · exact he.2 heq (show u ∈ arc c from ⟨hu,hz⟩)
  · exact hl.2 heq.symm (show u ∈ arc c from ⟨hu,hz⟩)

end CapillaryBS.Jensen
