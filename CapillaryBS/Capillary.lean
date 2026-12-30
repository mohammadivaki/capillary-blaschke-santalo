import CapillaryBS.Rim
import CapillaryBS.Linear
import CapillaryLp.ChangeSigma

/-! # The capillary inequality in Gauss coordinates -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryLp CapillaryLp.Double
variable {θ R : ℝ} {u v : E n → ℝ}

theorem positive_of_symm (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hs : Linear.Unconditional R u) : Positive R u := by
  intro x hx
  exact hu.support_pos hn hR (fun y hy => hs _ (by simpa using hy : -y ∈ disk n R)
    y hy (by simp)) hx

theorem cap_product (hn : 0 < n) (hθ : Acute θ) (hu : Cap (tan θ) u)
    (hs : Linear.Unconditional (tan θ) u) :
    volume.real (solid (tan θ) u : Set (E (n+1))) * Linear.polar (tan θ) u ≤
      volume.real (unitCap (n:=n) (cos θ))^2 ∧
    (volume.real (solid (tan θ) u : Set (E (n+1))) * Linear.polar (tan θ) u =
      volume.real (unitCap (n:=n) (cos θ))^2 →
      ∃ t : ℝ, 0 < t ∧ (solid (tan θ) u : Set (E (n+1))) = t • unitCap (cos θ)) := by
  have hp := positive_of_symm hn hθ.tan_pos hu hs
  have h0 := Linear.reflected_interior hn hθ.tan_pos hu hp
  have hK : Unconditional (reflected (solid (tan θ) u)) :=
    Linear.reflected_unconditional hn hθ.tan_pos hu hs
  have H := inequality_24 hθ.cos_pos (cos_acute_lt hθ) h0 hK
  rw [Linear.reflected_volume hn hθ.tan_pos hu,Linear.reflected_polar hn hθ hu] at H
  refine ⟨H.1,fun he => ?_⟩
  obtain ⟨w,hw⟩ := H.2 he
  have hd := equality_upper hθ.cos_pos (cos_acute_lt hθ) h0 hK hw
  rw [Linear.reflected_upper hn hθ.tan_pos hu] at hd
  let a := ex (-w)
  have ha : ∀ i, 0 < a i := ex_pos _
  have heq := lemma_2_4 hθ.cos_pos (cos_acute_lt hθ) a ha
    (Linear.diag_contact hn hθ hu a ha hd)
  refine ⟨z a,ha _,hd.trans ?_⟩
  change diag a '' _ = (fun x => z a • x) '' _
  apply Set.image_congr
  intro x _
  ext i
  exact congrArg (· * x i) (heq i)

theorem sheet_iff_solid (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v) :
    sheet R u = sheet R v ↔ solid R u = solid R v := by
  constructor
  · intro he
    have H := hu.supports
    rw [he] at H
    have eq : EqOn u v (disk n R) := fun x hx =>
      (div_left_inj₀ (w_pos x).ne').mp (H.unique hv.supports hx)
    apply ConvexBody.ext
    rw [coe_solid hn hR hu,coe_solid hn hR hv]
    congr 1
    ext z
    exact and_congr_right fun _ => forall_congr' fun x =>
      forall_congr' fun hx => by rw [eq hx]
  · intro he
    apply image_congr
    intro x hx
    have hu' := solid_patch hn hR hu
    rw [he] at hu'
    have hv' := solid_patch hn hR hv
    have he' := (patch_support hu' hx).symm.trans (patch_support hv' hx)
    have h : u x = v x := (div_left_inj₀ (w_pos x).ne').mp he'
    exact congrArg (ambient n) (hv'.eq _ (hu'.mem _ hx) _ hx (by rwa [plane_point_self]))

theorem sheet_scale (hu : Cap R u) (t : ℝ) :
    sheet R (t • u) = t • sheet R u := by
  rw [sheet,sheet,← Set.image_smul,Set.image_image]
  apply image_congr
  intro x hx
  rw [position,position,point_smul (hu.reg.diff hx),map_smul]

theorem round_iff (hn : 0 < n) (hθ : Acute θ) (hu : Cap (tan θ) u)
    {t : ℝ} (ht : 0 < t) :
    sheet (tan θ) u = t • Wide.unitCap n θ ↔
      (solid (tan θ) u : Set (E (n+1))) = t • unitCap (cos θ) := by
  have hm := model_cap n (tan θ)
  rw [Wide.unitCap_acute n hθ,← model_sheet,← sheet_scale hm,
    sheet_iff_solid hn hθ.tan_pos hu (hm.smul ht),solid_smul hn hθ.tan_pos hm ht,
    ← Linear.model_eq_unitCap hn hθ,← ConvexBody.coe_smul]
  exact ⟨fun h => congrArg (fun K : ConvexBody (E (n+1)) => (K : Set (E (n+1)))) h,
    ConvexBody.ext⟩

theorem round_polar (n : ℕ) (R t : ℝ) :
    Linear.polar R (t • model (n:=n) R) = Linear.polar R (model (n:=n) R) / t^(n+1) := by
  unfold Linear.polar
  rw [div_right_comm _ (n+1:ℝ),← integral_div (t^(n+1))]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_comm t,← div_div,div_pow,div_mul_eq_mul_div]

theorem round_product (hn : 0 < n) (hθ : Acute θ) (hu : Cap (tan θ) u)
    {t : ℝ} (ht : 0 < t) (he : sheet (tan θ) u = t • Wide.unitCap n θ) :
    volume.real (solid (tan θ) u : Set (E (n+1))) * Linear.polar (tan θ) u =
      volume.real (unitCap (n:=n) (cos θ))^2 := by
  let R := tan θ
  have hm := model_cap n R
  have hh := he
  rw [Wide.unitCap_acute n hθ,← model_sheet,← sheet_scale hm,
    sheet_iff_solid hn hθ.tan_pos hu (hm.smul ht)] at hh
  have hp : Linear.polar R u = Linear.polar R (t • model (n:=n) R) := by
    have H := solid_patch hn hθ.tan_pos hu
    rw [hh] at H
    exact (Linear.capIntegral_polar hθ _ (fun _ hx => patch_support H hx)).symm.trans
      (Linear.capIntegral_polar hθ _ (fun _ hx =>
        patch_support (solid_patch hn hθ.tan_pos (hm.smul ht)) hx))
  have hm' : Linear.polar R (model (n:=n) R) = volume.real (unitCap (n:=n) (cos θ)) := by
    rw [Polar.volume_unitCap hθ.cos_pos (cos_acute_lt hθ)]
    exact (Linear.capIntegral_polar hθ _ (fun x _ => Linear.ell_direction hθ x)).symm
  have hs := (round_iff hn hθ hu ht).mp he
  rw [hs,hp,round_polar n R t,hm',Measure.real,volume.addHaar_smul_of_nonneg ht.le,
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),Measure.real]
  field_simp

end CapillaryBS
