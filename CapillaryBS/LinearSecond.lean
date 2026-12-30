import CapillaryBS.LinearPolar

/-! # The second derivative of the volume product -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

def product (R : ℝ) (f : E n → ℝ) (t : ℝ) :=
  vol R (model R + t • (model R * f)) * dual R f t

def product' (R : ℝ) (f : E n → ℝ) (t : ℝ) :=
  vol' R (model R + t • (model R * f)) (model R * f) * dual R f t +
    vol R (model R + t • (model R * f)) * dual' R f t

def product'' (R : ℝ) (f : E n → ℝ) :=
  vol'' R (model R * f) * vol R (model (n:=n) R) - 2 * moment R f ^ 2 +
    vol R (model (n:=n) R) * (((n:ℝ)+2) * moment R (fun x => f x ^ 2))

theorem product_deriv (hn : 0 < n) (hR : 0 < R) (hf : C2 R f) (hb : Neumann R f) :
    ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (product R f) (product' R f t) t := by
  filter_upwards [variation_cap hR hf hb,dual_deriv hf] with t ht hd
  exact (vol_deriv hn hR (model_cap n R).reg (psi_reg hf) (psi_robin hf hb)
    ht.1 ht.2).fun_mul hd

theorem product_second (hn : 0 < n) (hR : 0 < R) (hf : C2 R f) (hb : Neumann R f) :
    HasDerivAt (product' R f) (product'' R f) 0 := by
  obtain ⟨hc,hp⟩ := (variation_cap hR hf hb).self_of_nhds
  have ha := vol_deriv hn hR (model_cap n R).reg (psi_reg hf) (psi_robin hf hb) hc hp
  have he := ((vol_second hn (psi_reg hf)).fun_mul (dual_deriv hf).self_of_nhds).fun_add
    (ha.fun_mul (dual_second hf))
  convert he using 1 <;> try rfl
  simp only [product'',zero_smul,add_zero,dual_zero,dual'_zero,vol'_zero]
  ring

theorem local_max (hn : 0 < n) (hR : 0 < R) (hBS : ProductBound n R)
    (hf : C2 R f) (hb : Neumann R f) (hu : Unconditional R f) :
    IsLocalMax (product R f) 0 := by
  show ∀ᶠ t in 𝓝 (0:ℝ), product R f t ≤ product R f 0
  filter_upwards [variation_cap hR hf hb] with t ht
  have he := hBS _ ht.1 ht.2 (variation_unconditional hu t)
  rw [volume_formula hn hR ht.1 ht.2,dual_formula hR,
    volume_formula hn hR (model_cap n R) (model_positive n hR)] at he
  simpa only [product,zero_smul,add_zero,dual_zero,pow_two] using he

theorem linearized (hn : 0 < n) (hR : 0 < R) (hBS : ProductBound n R)
    (hf : C2 R f) (hb : Neumann R f) (hu : Unconditional R f) :
    (vol'' R (model R * f) + ((n:ℝ)+2) * moment R (fun x => f x ^ 2)) / (n+1:ℝ) ≤
      2 * (n+1:ℝ) * (moment R f / (n+1:ℝ)) ^ 2 / vol R (model (n:=n) R) := by
  have he := second_nonpos (local_max hn hR hBS hf hb hu) (product_deriv hn hR hf hb)
    (product_second hn hR hf hb)
  unfold product'' at he
  rw [le_div_iff₀ (vol_pos hn hR)]
  field_simp
  linarith only [he]

end CapillaryBS.Linear
