import CapillaryBS.LinearLaplacian

/-! # Theorem 1.2. Linearization at the translated spherical cap -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

variable {Φ : E (n+1) → ℝ}

theorem coneIntegral_laplace_shift (hn : 0 < n) (hθ : Acute θ) (hf : C2 (Real.tan θ) f)
    (he : EqOn f (Wide.pull θ Φ) (disk n (Real.tan θ))) (a : ℝ) :
    coneIntegral θ (fun q => Φ q * (centroLaplacian θ Φ q + a * Φ q)) =
      (vol'' (Real.tan θ) (model (Real.tan θ) * f) +
        (a-n) * moment (Real.tan θ) (fun x => f x ^ 2)) / (n+1:ℝ) := by
  let R := Real.tan θ
  let v : E n → ℝ := model R * f
  let G (x : E n) := f x * (sigma 1 v x - n * f x + a * f x)
  have he' : EqOn G (Wide.pull θ (fun q => Φ q *
      (centroLaplacian θ Φ q + a * Φ q))) (disk n R) := by
    intro x hx
    change G x = Wide.pull θ Φ x * (centroLaplacian θ Φ (zeta R x) + a * Wide.pull θ Φ x)
    rw [← he hx,laplace_eq hn hθ hf he hx]
  have hv := psi_reg hf
  have hc := DiskSpace.variation_cont hn n (model_cap n R).reg (model_cap n R).reg hv
  rw [coneIntegral_eq hθ he']
  congr 1
  unfold moment vol''
  rw [← integral_const_mul,← integral_add]
  case hf => exact (hv.cont.mul (continuousOn_const.mul hc)).integrableOn_compact (disk_compact n R)
  case hg => exact (continuousOn_const.mul
    ((density_cont n R).mul (hf.cont.pow 2))).integrableOn_compact (disk_compact n R)
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x _ => ?_
  rw [← trace_density hn]
  simp only [G,v,R,density,Pi.mul_apply]
  ring

theorem volume_product (hn : 0 < n) (hR : 0 < R) (hf : C2 R f) (hb : Neumann R f) :
    ∀ᶠ t : ℝ in 𝓝 0,
      volume.real (solid R (model R + t • (model R * f)) : Set (E (n+1))) *
        polar R (model R + t • (model R * f)) = product R f t := by
  filter_upwards [variation_cap hR hf hb] with t ht
  rw [volume_formula hn hR ht.1 ht.2,dual_formula hR]
  rfl

/-- The second variation on p. 11 in terms of the cone-volume measure. -/
theorem second_formula (hn : 0 < n) (hθ : Acute θ) (hf : C2 (Real.tan θ) f)
    (he : EqOn f (Wide.pull θ Φ) (disk n (Real.tan θ))) :
    product'' (Real.tan θ) f / (n+1:ℝ) =
      coneIntegral θ (fun q => Φ q * (centroLaplacian θ Φ q + n * Φ q)) *
        coneIntegral θ (fun _ : E (n+1) => 1) -
      2 * (n+1:ℝ) * coneIntegral θ Φ ^ 2 +
      ((n:ℝ)+2) * coneIntegral θ (fun _ : E (n+1) => 1) * coneIntegral θ (fun q => Φ q ^ 2) := by
  have he2 : EqOn (fun x => f x ^ 2) (Wide.pull θ (fun q => Φ q ^ 2)) (disk n (Real.tan θ)) :=
    fun x hx => congrArg (· ^ 2) (he hx)
  rw [product'',coneIntegral_laplace_shift hn hθ hf he,coneIntegral_eq hθ he,
    coneIntegral_eq hθ he2,coneIntegral_one n hθ]
  field_simp
  ring

/-- Theorem 1.2 follows from the volume-product bound of Theorem 1.1.
The ambient dimension in this notation is n+1. -/
theorem theorem_1_2_of_bound (hn : 0 < n) (hθ : Acute θ)
    (hBS : ProductBound n (Real.tan θ))
    (hf : ContDiffOn ℝ 2 Φ (Wide.unitCap n θ)) (hu : UnconditionalOnCap θ Φ)
    (hb : NeumannOnCap θ Φ) :
    coneIntegral θ (fun q => Φ q * (centroLaplacian θ Φ q + 2 * (n+1:ℝ) * Φ q)) ≤
      2 * (n+1:ℝ) * (coneIntegral θ Φ) ^ 2 / coneIntegral θ (fun _ : E (n+1) => 1) := by
  obtain ⟨f,hreg,he⟩ := Wide.extend_two hθ hf
  have hN := pull_neumann hθ hb hreg he
  have hU := pull_unconditional hθ hu he
  have hm := local_max hn hθ.tan_pos hBS hreg hN hU
  have hP := second_nonpos hm (product_deriv hn hθ.tan_pos hreg hN)
    (product_second hn hθ.tan_pos hreg hN)
  have hP' := div_nonpos_of_nonpos_of_nonneg hP (by positivity : (0:ℝ) ≤ n+1)
  rw [second_formula hn hθ hreg he] at hP'
  have hv : 0 < coneIntegral θ (fun _ : E (n+1) => 1) := by
    rw [coneIntegral_one n hθ]
    exact vol_pos hn hθ.tan_pos
  have he2 : EqOn (fun x => f x ^ 2) (Wide.pull θ (fun q => Φ q ^ 2)) (disk n (Real.tan θ)) :=
    fun _ hx => congrArg (· ^ 2) (he hx)
  have hsum : coneIntegral θ (fun q => Φ q * (centroLaplacian θ Φ q + 2 * (n+1:ℝ) * Φ q)) =
      coneIntegral θ (fun q => Φ q * (centroLaplacian θ Φ q + n * Φ q)) +
        ((n:ℝ)+2) * coneIntegral θ (fun q => Φ q ^ 2) := by
    rw [coneIntegral_laplace_shift hn hθ hreg he,coneIntegral_laplace_shift hn hθ hreg he,
      coneIntegral_eq hθ he2]
    ring
  rw [hsum,le_div_iff₀ hv]
  linarith only [hP']

end CapillaryBS.Linear
