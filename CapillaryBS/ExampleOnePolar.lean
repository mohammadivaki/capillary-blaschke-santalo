import CapillaryBS.ExampleOneSupport
import CapillaryBS.Polar

/-! # The polar volume on the patch Dθ -/

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.ExampleOne
open CapillaryBS.Dual CapillaryBS.Oblique CapillaryLp.Steiner
variable {n : ℕ} {θ b c t l H r : ℝ} {x y u : E (n+1)}

theorem patch_compact (n : ℕ) (c : ℝ) : IsCompact (patch n c) :=
  (arc_compact n c).inter_right (isClosed_le (z_cont n) continuous_const)

theorem direction_exists (hn : 0 < n) (ht : -1 < t) (ht' : t < 0) :
    ∃ u : E (n+1), ‖u‖ = 1 ∧ z u = t := by
  let i : Fin n := ⟨0,hn⟩
  let e : E (n+1) := EuclideanSpace.single i.castSucc 1
  have he : z e = 0 := by simp [z,e,EuclideanSpace.single,Fin.castSucc_ne_last]
  have hnorm : ‖e‖ = 1 := by simp [e]
  let a := Real.sqrt (1-t^2)
  have ha : a^2 = 1-t^2 := Real.sq_sqrt (by nlinarith)
  refine ⟨a • e + t • axial n,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_smul_left,inner_ax,he,norm_ax_sq,
      norm_smul,hnorm,mul_one,Real.norm_eq_abs,sq_abs,ha]
    ring
  · rw [z_add,z_smul,z_smul,he,axis_z,mul_one,mul_zero,zero_add]

theorem patch_pos (hn : 0 < n) (hc : c ∈ Ioo (-1) 0) :
    0 < (angular (E (n+1))).real (patch n c) := by
  let S := sphere (0:E (n+1)) 1
  let A := {q : S | z (q:E (n+1)) ∈ Ioo c (c/2)}
  have ho : IsOpen A := isOpen_Ioo.preimage ((z_cont n).comp continuous_subtypeVal)
  obtain ⟨q,hq,hz⟩ := direction_exists hn (t:=3*c/4) (by linarith [hc.1]) (by linarith [hc.2])
  have hm : A.Nonempty :=
    ⟨⟨q,mem_sphere_zero_iff_norm.mpr hq⟩,show z q ∈ Ioo c (c/2) from
      ⟨by linarith [hc.2],by linarith [hc.2]⟩⟩
  have hs : A ⊆ Subtype.val ⁻¹' patch n c := fun p hp =>
    ⟨⟨mem_sphere_zero_iff_norm.mp p.2,hp.1.le⟩,hp.2.le⟩
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [angular_apply (patch_compact n c).measurableSet]
  exact ((ho.measure_pos ((volume : Measure (E (n+1))).toSphere) hm).trans_le (measure_mono hs)).ne'

def coef (n : ℕ) (c : ℝ) :=
  (angular (E (n+1))).real (patch n c) * (1-c^2) / (n+1:ℝ)

theorem coef_pos (hn : 0 < n) (hc : c ∈ Ioo (-1) 0) : 0 < coef n c :=
  div_pos (mul_pos (patch_pos hn hc) (by nlinarith [hc.1,hc.2])) (by positivity)

theorem patch_lower (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) (hu : u ∈ patch n c) :
    (1-c^2) * b^(n+1) ≤ (ell c u)^(n+2) / (h c b u)^(n+1) := by
  have hpos := ell_pos hc hu.1
  have hb' : 0 < b := by linarith
  rw [patch_support hc hb hu,pow_succ (ell c u) (n+1),div_pow,div_div_eq_mul_div,
    mul_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ hpos.ne')]
  exact mul_le_mul_of_nonneg_right (ell_lower hc hu.1) (by positivity)

theorem polar_lower (n : ℕ) (hc : c ∈ Ioo (-1) 0) (hb : 1 ≤ b) :
    coef n c * b^(n+1) ≤ volume.real (Polar.body c (h (n:=n) c b)) := by
  let μ := angular (E (n+1))
  let G (u : E (n+1)) := ell c u ^ (n+2) / h c b u ^ (n+1)
  have hc' : |c| < 1 := by rw [abs_of_neg hc.2]; linarith [hc.1]
  have hs : patch n c ⊆ arc n c := fun _ hx => hx.1
  have hi : IntegrableOn G (arc n c) μ := by
    have hl : Continuous (ell (n:=n) c) := continuous_const.sub (continuous_const.mul (z_cont n))
    exact (((hl.pow _).continuousOn).div ((h_cont n c b).pow _).continuousOn
      (fun _ hx => pow_ne_zero _ (h_pos hc hb hx).ne')).integrableOn_compact (arc_compact n c)
  have hsub : (∫ u in patch n c, G u ∂μ) ≤ ∫ u in arc n c, G u ∂μ := by
    refine setIntegral_mono_set hi ?_ (Eventually.of_forall fun _ h => hs h)
    filter_upwards [ae_restrict_mem (arc_compact n c).measurableSet] with u hu
    exact div_nonneg (pow_nonneg (ell_pos hc hu).le _) (pow_nonneg (h_pos hc hb hu).le _)
  have hlow : (∫ _ in patch n c, (1-c^2)*b^(n+1) ∂μ) ≤ ∫ u in patch n c, G u ∂μ :=
    setIntegral_mono_on (integrable_const _) (hi.mono_set hs)
      (patch_compact n c).measurableSet (fun _ hu => patch_lower hc hb hu)
  rw [setIntegral_const,smul_eq_mul] at hlow
  have he : {u : E (n+1) | c ≤ z u} =ᵐ[μ] arc n c := by
    filter_upwards [angular_sphere] with u hu
    simp [arc,hu]
  rw [Polar.volume_body_abs hc' (h_cont n c b) (fun u hv hz => h_pos hc hb ⟨hv,hz⟩),
    capIntegral,Measure.restrict_congr_set he]
  refine le_trans ?_ (div_le_div_of_nonneg_right (hlow.trans hsub) (by positivity : 0 ≤ (n+1:ℝ)))
  unfold coef μ
  exact le_of_eq (by ring)

end CapillaryBS.ExampleOne
