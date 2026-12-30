import CapillaryBS.LinearSecond
import CapillaryLp.CapPairing
import CapillaryLp.PrescribedRegularity

/-! # The test functions and the cone-volume measure on the cap -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

variable {Φ : E (n+1) → ℝ}

def UnconditionalOnCap (θ : ℝ) (Φ : E (n+1) → ℝ) : Prop :=
  ∀ q ∈ Wide.unitCap n θ, ∀ r ∈ Wide.unitCap n θ,
    (∀ i, |q i| = |r i|) → Φ q = Φ r

def NeumannOnCap (θ : ℝ) (Φ : E (n+1) → ℝ) : Prop :=
  ∀ q ∈ Wide.unitCap n θ ∩ ground n, Wide.capConormal θ Φ q = 0

def coneIntegral (θ : ℝ) (Φ : E (n+1) → ℝ) : ℝ :=
  Wide.capIntegral θ (fun q => Wide.weight θ q * Φ q) / (n+1:ℝ)

theorem zeta_abs {x y : E n} (he : ∀ i, |x i| = |y i|) (R : ℝ) (i : Fin (n+1)) :
    |zeta R x i| = |zeta R y i| := by
  have hw : w x = w y := by simp only [w,real_inner_self_eq_norm_sq,norm_eq he]
  rw [zeta_chart,zeta_chart]
  cases i using Fin.lastCases with
  | last => simp only [ambient_last,chart,normal,pole,Prod.snd_sub,hw]
  | cast j =>
    simp only [ambient_castSucc,chart,normal,pole,Prod.fst_sub,sub_zero,hw,
      PiLp.smul_apply,smul_eq_mul,abs_mul,he]

theorem pull_unconditional (hθ : Acute θ) (hu : UnconditionalOnCap θ Φ)
    (he : EqOn f (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    Unconditional (Real.tan θ) f := by
  intro x hx y hy ha
  have hm := (Wide.zeta_bijective n hθ).mapsTo
  rw [he hx,he hy]
  exact hu _ (hm hx) _ (hm hy) (zeta_abs ha _)

theorem pull_neumann (hθ : Acute θ) (hb : NeumannOnCap θ Φ) (hf : C2 (Real.tan θ) f)
    (he : EqOn f (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    Neumann (Real.tan θ) f := by
  intro x hx
  have hd : x ∈ disk n (Real.tan θ) := by simp [disk,hx]
  have h := hb _ ⟨(Wide.zeta_bijective n hθ).mapsTo hd,(Wide.zeta_ground hθ).mpr hx⟩
  rw [Wide.capConormal_zeta hθ hd (hf.diff hd) he,mu,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (div_pos (sq_pos_of_pos (w_pos x)) hθ.tan_pos).ne'

theorem coneIntegral_eq (hθ : Acute θ)
    (he : EqOn f (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    coneIntegral θ Φ = moment (Real.tan θ) f / (n+1:ℝ) := by
  rw [coneIntegral,Wide.capIntegral_chart hθ,moment]
  congr 1
  refine setIntegral_congr_fun (disk_compact n _).measurableSet fun x hx => ?_
  change sphericalDensity x * (Wide.pull θ (Wide.weight θ) x * Wide.pull θ Φ x) = _
  rw [Wide.weight_pull hθ, ← he hx, sphericalDensity,ell,support,density]
  have hw := (w_pos x).ne'
  field_simp

theorem coneIntegral_one (n : ℕ) (hθ : Acute θ) :
    coneIntegral θ (fun _ : E (n+1) => 1) = vol (Real.tan θ) (model (n:=n) (Real.tan θ)) := by
  rw [coneIntegral_eq (f:=fun _ => 1) hθ (fun _ _ => rfl)]
  simp [moment,density,vol]

end CapillaryBS.Linear
