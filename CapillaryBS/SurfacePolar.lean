import CapillaryBS.Polar
import CapillaryBS.LinearBridge
import CapillaryLp.ChangeSigma
import CapillaryBS.Body

/-! # The capillary polar in terms of the inverse capillary Gauss map, pp. 2–3 -/
noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace
namespace CapillaryBS
open CapillaryLp

variable {n : ℕ} {θ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)}
  {ν : E (n+1) → E (n+1)}

/-- The region bounded by the radial graph Y and the ground plane. -/
def surfacePolar (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) :
    Set (E (n+1)) :=
  {x | ∃ q ∈ Wide.unitCap n θ, ∃ r : ℝ, 0 ≤ r ∧
    r ≤ Wide.weight θ q / Wide.capSupport θ Γ ν q ∧ x = r • q}

theorem surface_support_eq (hθ : Wide.Angle θ) (h : CapillarySurface θ Γ K ν)
    {q : E (n+1)} (hq : q ∈ Wide.unitCap n θ) :
    Wide.capSupport θ Γ ν q = K.innerSupportFun (Wide.translate θ q) := by
  have hm := (Wide.support_max h hθ hq).2
  obtain ⟨x,hx,he⟩ := hm.1
  obtain ⟨y,hy,hy'⟩ := K.exists_mem_inner_eq_innerSupportFun (Wide.translate θ q)
  exact le_antisymm (he.ge.trans (ConvexBody.inner_le_innerSupportFun _ hx)) (hm.2 ⟨y,hy,hy'⟩)

theorem surface_radius_eq (hθ : Wide.Angle θ) (h : CapillarySurface θ Γ K ν)
    {q : E (n+1)} (hq : q ∈ Wide.unitCap n θ) :
    Wide.weight θ q / Wide.capSupport θ Γ ν q =
      Polar.radius (cos θ) K.innerSupportFun (Wide.translate θ q) := by
  rw [Wide.weight_eq,height_last,surface_support_eq hθ h hq,Polar.radius,z]

theorem surfacePolar_eq (hθ : Wide.Angle θ) (h : CapillarySurface θ Γ K ν) :
    surfacePolar θ Γ ν = Polar.body (cos θ) K.innerSupportFun := by
  have hb := Wide.translated_bijective n θ
  have he (q : E (n+1)) : Wide.translate θ q - cos θ • axial n = q := by
    rw [Wide.translate,vertical_last]
    exact add_sub_cancel_right _ _
  ext x
  constructor
  · rintro ⟨q,hq,r,hr,hle,rfl⟩
    have hu := hb.mapsTo hq
    rw [surface_radius_eq hθ h hq] at hle
    exact ⟨Wide.translate θ q,hu.1,hu.2.trans_eq (height_last _),r,hr,hle,by rw [he]⟩
  · rintro ⟨d,hd,hz,r,hr,hle,rfl⟩
    obtain ⟨q,hq,rfl⟩ := hb.surjOn (show d ∈ Wide.directions n θ from
      ⟨hd,hz.trans_eq (height_last d).symm⟩)
    rw [← surface_radius_eq hθ h hq] at hle
    exact ⟨q,hq,r,hr,hle,by rw [he]⟩

open Double

theorem surfacePolar_reflected (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    {u : E n → ℝ} (hu : Cap (tan θ) u) (hk : K = solid (tan θ) u) :
    surfacePolar θ Γ ν = Polar.body (cos θ) (reflected (solid (tan θ) u)).innerSupportFun := by
  rw [surfacePolar_eq (Wide.of_acute hθ) h,hk]
  ext x
  apply exists_congr
  intro d
  refine and_congr_right (fun hd => and_congr_right (fun hz => ?_))
  obtain ⟨p,hp,rfl⟩ := (mem_normalCap hθ (d:=d)).mpr ⟨hd,hz.trans_eq (height_last d).symm⟩
  simp only [Polar.radius,patch_support (solid_patch hn hθ.tan_pos hu) hp,
    patch_support (reflected_patch hn hθ.tan_pos hu) hp]

theorem surfacePolar_volume (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    {u : E n → ℝ} (hu : Cap (tan θ) u) (hp : Positive (tan θ) u) (hk : K = solid (tan θ) u) :
    volume.real (surfacePolar θ Γ ν) = Linear.polar (tan θ) u := by
  have hi := Linear.reflected_interior hn hθ.tan_pos hu hp
  rw [surfacePolar_reflected hn hθ h hu hk,
    Polar.volume_body hθ.cos_pos (Wide.of_acute hθ).upper (support_cont hi)
      (fun q hq => CapillaryBS.support_pos hi (norm_pos_iff.mp (by rw [hq]; norm_num))),
    Linear.reflected_polar hn hθ hu]

end CapillaryBS
