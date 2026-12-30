import CapillaryBS.PLMidpoint

/-! # Halfspace masses of a positive continuous density -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology
namespace CapillaryBS.PL
set_option maxHeartbeats 1300000

variable {d : ℕ} {f g h : E d → ℝ}

variable {e : E d}

def half (e : E d) (a : ℝ) : Set (E d) := {x | ⟪x,e⟫ ≤ a}

theorem measurable_half (e : E d) (a : ℝ) : MeasurableSet (half e a) :=
  measurableSet_le (by fun_prop) measurable_const

def mass (f : E d → ℝ) (e : E d) (a : ℝ) := ∫ x in half e a, f x

private theorem hit (he : e ≠ 0) (t : ℝ) : ∃ x, ⟪x,e⟫ = t := by
  refine ⟨(t/⟪e,e⟫) • e,?_⟩
  rw [real_inner_smul_left,div_mul_cancel₀ _ (inner_self_ne_zero.mpr he)]

private theorem null_level (he : e ≠ 0) (a : ℝ) :
    ∀ᵐ x ∂volume, ⟪x,e⟫ ≠ a := by
  let L : AffineSubspace ℝ (E d) :=
    ⟨{x | ⟪x,e⟫ = a},by
      intro c x y w hx hy hw
      change ⟪c • (x-y)+w,e⟫ = a
      rw [inner_add_left,real_inner_smul_left,inner_sub_left,
        show ⟪x,e⟫ = a from hx,show ⟪y,e⟫ = a from hy,show ⟪w,e⟫ = a from hw]
      ring⟩
  have hn : L ≠ ⊤ := by
    intro ht
    obtain ⟨x,hx⟩ := hit he (a+1)
    have h : x ∈ L := by rw [ht]; trivial
    change ⟪x,e⟫ = a at h
    linarith
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact Measure.addHaar_affineSubspace volume L hn

theorem Density.mono (F : Density f) (he : e ≠ 0) : StrictMono (mass f e) := by
  intro a b hab
  have hsub : half e a ⊆ half e b := fun _ hx => le_trans hx hab.le
  rw [mass,mass,← sub_pos,← setIntegral_sdiff (measurable_half e a) F.int.integrableOn hsub]
  let S := (fun x => ⟪x,e⟫) ⁻¹' Ioo a b
  have hS : IsOpen S := isOpen_Ioo.preimage (by fun_prop)
  have hn : S.Nonempty := by
    obtain ⟨t,hat,htb⟩ := exists_between hab
    obtain ⟨x,hx⟩ := hit he t
    exact ⟨x,show ⟪x,e⟫ ∈ Ioo a b by rw [hx]; exact ⟨hat,htb⟩⟩
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => (F.pos x).le) F.int.integrableOn).2
  refine (hS.measure_pos volume hn).trans_le (measure_mono ?_)
  intro x hx
  change ⟪x,e⟫ ∈ Ioo a b at hx
  exact ⟨(F.pos x).ne',hx.2.le,hx.1.not_ge⟩

private theorem limit_mass (F : Density f) {l : Filter ℝ} [l.IsCountablyGenerated]
    {φ : E d → ℝ} (h : ∀ᵐ x ∂volume, ∀ᶠ a in l, (half e a).indicator f x = φ x) :
    Tendsto (mass f e) l (𝓝 (∫ x, φ x)) := by
  have hm : mass f e = fun a => ∫ x, (half e a).indicator f x :=
    funext fun a => (integral_indicator (measurable_half e a)).symm
  rw [hm]
  apply tendsto_integral_filter_of_dominated_convergence f
    (Eventually.of_forall fun a => (F.int.indicator (measurable_half e a)).aestronglyMeasurable)
    _ F.int
  · filter_upwards [h] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun _ h' => h'.symm)
  · refine Eventually.of_forall fun a => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ half e a
    · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_pos (F.pos x)]
    · rw [indicator_of_notMem hx,norm_zero]
      exact (F.pos x).le

theorem Density.cont_mass (F : Density f) (he : e ≠ 0) : Continuous (mass f e) := by
  apply continuous_iff_continuousAt.2
  intro a
  change Tendsto (mass f e) (𝓝 a) (𝓝 (∫ x in half e a, f x))
  rw [← integral_indicator (measurable_half e a)]
  apply limit_mass F
  filter_upwards [null_level he a] with x hx
  rcases hx.lt_or_gt with h|h
  · filter_upwards [lt_mem_nhds h] with b hb
    rw [indicator_of_mem (show x ∈ half e a from h.le),
      indicator_of_mem (show x ∈ half e b from le_of_lt hb)]
  · filter_upwards [gt_mem_nhds h] with b hb
    rw [indicator_of_notMem (show x ∉ half e a from h.not_ge),
      indicator_of_notMem (show x ∉ half e b from not_le_of_gt hb)]

theorem Density.lower (F : Density f) (e : E d) : Tendsto (mass f e) atBot (𝓝 0) := by
  rw [← integral_zero (μ := volume) (E d) ℝ]
  apply limit_mass F
  refine Eventually.of_forall fun x => ?_
  filter_upwards [eventually_lt_atBot ⟪x,e⟫] with a ha
  exact indicator_of_notMem (show x ∉ half e a from ha.not_ge) _

theorem Density.upper (F : Density f) (e : E d) :
    Tendsto (mass f e) atTop (𝓝 (∫ x, f x)) := by
  apply limit_mass F
  refine Eventually.of_forall fun x => ?_
  filter_upwards [eventually_ge_atTop ⟪x,e⟫] with a ha
  exact indicator_of_mem (show x ∈ half e a from ha) _

end CapillaryBS.PL
