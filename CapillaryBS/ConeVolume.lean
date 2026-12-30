import CapillaryBS.SurfacePolar
import CapillaryBS.Linear
import CapillaryLp.PrincipalCurvatures

/-! # The two cone-volume integrals on p. 3 -/

noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace
namespace CapillaryBS
open CapillaryLp

variable {n : ℕ} {θ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)}
  {ν : E (n+1) → E (n+1)} {u : E n → ℝ} {q : E (n+1)}

/-- The support divided by the support of the unit spherical cap. -/
def surfaceSigma (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (q : E (n+1)) :=
  Wide.capSupport θ Γ ν q / Wide.weight θ q

/-- Gauss curvature at the point with capillary Gauss image q. -/
def surfaceGauss (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (q : E (n+1)) :=
  (principalCurvatures Γ ν (Wide.inverseNormal θ Γ ν q)).prod

theorem surfaceGauss_pos (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (hq : q ∈ Wide.unitCap n θ) : 0 < surfaceGauss θ Γ ν q :=
  Multiset.prod_pos (h.principal_positive hθ hn (Wide.inverse_right h (Wide.of_acute hθ) hq).1).2

/-- The product of the principal radii is the reciprocal of the Gauss curvature. -/
theorem surfaceGauss_inv (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (hq : q ∈ Wide.unitCap n θ) :
    (surfaceGauss θ Γ ν q)⁻¹ = Wide.roundSigma θ n (Wide.capSupport θ Γ ν) q := by
  obtain ⟨u,hu,_,hg,_,he⟩ := h.parametrization hθ hn
  have hm : MapsTo (position u) (disk n (tan θ)) Γ := by
    rw [hg]
    exact fun _ hx => mem_image_of_mem _ hx
  have hs : Supports (tan θ) Γ (support u) := hg.symm ▸ hu.supports
  have ha : Wide.AffineSupport θ (Wide.capSupport θ Γ ν) u :=
    ⟨hs.unique (Wide.support_pull h hθ),fun _ hx => Wide.changeChart_tensor h hθ hu hm he hx⟩
  obtain ⟨x,hx,rfl⟩ := (Wide.zeta_bijective n hθ).surjOn hq
  have hi : Wide.inverseNormal θ Γ ν (zeta (tan θ) x) = position u x := by
    have hh := Wide.inverse_left h (Wide.of_acute hθ) (hm hx)
    rw [translatedNormal,he _ hx] at hh
    rwa [zeta,shiftDown,pole_angle n hθ]
  rw [surfaceGauss,hi,← Multiset.esymm_card_eq_prod,(h.principal_positive hθ hn (hm hx)).1,
    principal_esymm hu hθ.tan_pos hx (h.charts _ (hm hx)) hm he le_rfl,
    ha.sigma_eq hθ hx (hu.reg _ hx) le_rfl]
  simp only [curvature,sigma,area,mixedHess,md_top,Nat.choose_self,Nat.cast_one,one_mul,inv_div]

theorem surfaceSigma_zeta (hθ : Acute θ) (ha : Wide.AffineSupport θ (Wide.capSupport θ Γ ν) u)
    {x : E n} (hx : x ∈ disk n (tan θ)) :
    surfaceSigma θ Γ ν (zeta (tan θ) x) = u x / model (tan θ) x := by
  change Wide.pull θ (Wide.capSupport θ Γ ν) x / Wide.pull θ (Wide.weight θ) x = _
  rw [← ha.value hx, Wide.weight_pull hθ, ell,support,support,div_div_div_cancel_right₀ (w_pos x).ne']

/-- Evenness in the horizontal variables on the translated cap. -/
def EvenOnCap (θ : ℝ) (s : E (n+1) → ℝ) : Prop :=
  ∀ q ∈ Wide.unitCap n θ, s (horizontalReflection q) = s q

theorem affine_positive (hn : 0 < n) (hθ : Acute θ) (hu : Cap (tan θ) u)
    (ha : Wide.AffineSupport θ (Wide.capSupport θ Γ ν) u)
    (he : EvenOnCap θ (Wide.capSupport θ Γ ν)) : Positive (tan θ) u := by
  have he' : EvenOn (tan θ) u := by
    intro x hx
    have hh := he _ ((Wide.zeta_bijective n hθ).mapsTo hx)
    rw [Wide.zeta_reflect] at hh
    change Wide.pull θ (Wide.capSupport θ Γ ν) (-x) = Wide.pull θ (Wide.capSupport θ Γ ν) x at hh
    rw [← ha.value (show -x ∈ disk n (tan θ) by simpa using hx),← ha.value hx,
      support,support,w_neg,div_left_inj₀ (w_pos x).ne'] at hh
    exact hh
  exact fun _ hx => hu.support_pos hn hθ.tan_pos he' hx

theorem surfaceSigma_pos (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (he : EvenOnCap θ (Wide.capSupport θ Γ ν)) (hq : q ∈ Wide.unitCap n θ) :
    0 < surfaceSigma θ Γ ν q := by
  obtain ⟨u,hu,_,_,_,ha⟩ := Wide.affine_of_surface h hn hθ
  obtain ⟨x,hx,rfl⟩ := (Wide.zeta_bijective n hθ).surjOn hq
  rw [surfaceSigma_zeta hθ ha hx]
  exact div_pos (affine_positive hn hθ hu ha he x hx) (model_pos hθ.tan_pos x)

/-- First volume identity on p. 3. -/
theorem cone_volume_polar (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (he : EvenOnCap θ (Wide.capSupport θ Γ ν)) :
    volume.real (surfacePolar θ Γ ν) =
      Linear.coneIntegral θ (fun q => 1 / surfaceSigma θ Γ ν q ^ (n+1)) := by
  obtain ⟨u,hu,_,_,hk,ha⟩ := Wide.affine_of_surface h hn hθ
  have hp := affine_positive hn hθ hu ha he
  rw [surfacePolar_volume hn hθ h hu hp hk,Linear.polar,Linear.coneIntegral,
    Wide.capIntegral_chart hθ]
  let R := tan θ
  let G (x : E n) := (model R x / u x)^(n+1) * ell R x
  rw [translated_integral n R G]
  congr 1
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
  change sphericalDensity x * ((model R x / u x)^(n+1) * ell R x) =
    sphericalDensity x * (Wide.pull θ (Wide.weight θ) x *
      (1 / surfaceSigma θ Γ ν (zeta R x)^(n+1)))
  rw [Wide.weight_pull hθ,surfaceSigma_zeta hθ ha hx,one_div,← inv_pow,inv_div,mul_comm (ell _ _)]

/-- Second volume identity on p. 3. -/
theorem cone_volume_body (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (he : EvenOnCap θ (Wide.capSupport θ Γ ν)) :
    volume.real (K : Set (E (n+1))) =
      Linear.coneIntegral θ (fun q => surfaceSigma θ Γ ν q / surfaceGauss θ Γ ν q) := by
  obtain ⟨u,hu,_,_,hk,ha⟩ := Wide.affine_of_surface h hn hθ
  have hp := affine_positive hn hθ hu ha he
  let R := tan θ
  have hσ : EqOn (fun x => u x / model R x * sigma n u x)
      (Wide.pull θ (fun q => surfaceSigma θ Γ ν q / surfaceGauss θ Γ ν q)) (disk n R) := by
    intro x hx
    change _ = surfaceSigma θ Γ ν (zeta R x) / surfaceGauss θ Γ ν (zeta R x)
    rw [surfaceSigma_zeta hθ ha hx,div_eq_mul_inv _ (surfaceGauss _ _ _ _),
      surfaceGauss_inv hn hθ h ((Wide.zeta_bijective n hθ).mapsTo hx),
      ha.sigma_eq hθ hx (hu.reg _ hx) le_rfl]
  rw [hk,Linear.volume_formula hn hθ.tan_pos hu hp,Linear.coneIntegral_eq hθ hσ,
    Linear.moment,Linear.vol]
  congr 1
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x _ => ?_
  have hw := (Hess_w_pos x).det_pos.ne'
  have hm := (model_pos hθ.tan_pos x).ne'
  simp only [Linear.density,sigma,area,mixedHess,md_top,Nat.choose_self,Nat.cast_one,one_mul,R]
  field_simp

theorem evenOnCap_of_evenSurface (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (he : EvenSurface Γ) : EvenOnCap θ (Wide.capSupport θ Γ ν) := by
  intro q hq
  obtain ⟨x,hx,rfl⟩ := (Wide.zeta_bijective n hθ).surjOn hq
  rw [Wide.zeta_reflect]
  exact (Wide.support_pull h hθ).even he _ hx

theorem evenOnCap_of_unconditional {s : E (n+1) → ℝ} (hθ : Acute θ)
    (hs : Linear.UnconditionalOnCap θ s) : EvenOnCap θ s := by
  intro q hq
  obtain ⟨x,hx,rfl⟩ := (Wide.zeta_bijective n hθ).surjOn hq
  rw [Wide.zeta_reflect]
  exact hs _ ((Wide.zeta_bijective n hθ).mapsTo (show -x ∈ disk n (tan θ) by simpa using hx))
    _ hq (Linear.zeta_abs (by simp) _)

theorem surface_support_pos (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (he : EvenOnCap θ (Wide.capSupport θ Γ ν)) (hq : q ∈ Wide.unitCap n θ) :
    0 < Wide.capSupport θ Γ ν q := by
  have hw := Wide.weight_positive (Wide.of_acute hθ) hq
  have hp := surfaceSigma_pos hn hθ h he hq
  rwa [surfaceSigma,div_pos_iff_of_pos_right hw] at hp

end CapillaryBS
