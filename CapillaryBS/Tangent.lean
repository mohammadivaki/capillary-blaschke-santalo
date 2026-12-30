import CapillaryBS.Pairing
import CapillaryBS.DualGradient
import CapillaryBS.DualInverse

/-! # The tangent inequality (2.2) -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

open CapillaryBS.Dual

theorem euler (hc : 0 < c) (h1 : c < 1) {b : E (n+1)} (hb : b ∈ pos (n+1)) :
    ⟪b,DV c b⟫ = 2 * V c b := by
  have hz : 0 < z b := hb _
  have ht := congrArg (fun w : ℝ => w^2) (translated_norm hc h1 hz)
  rw [norm_add_sq_real,real_inner_smul_right,inner_ax,norm_ax_sq] at ht
  have hr := root_pos hc h1 (norm_pos_z hz)
  have he : ‖b‖^2 + c * gaugeC c b * z b = root c b * gaugeC c b := by
    linear_combination ht + gaugeC c b * (gauge_relation hc h1 hz)
  rw [DV,real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,inner_ax,he,V]
  field_simp

def times (a b : E d) : E d := WithLp.toLp 2 (fun i => a i * b i)

private theorem curve_deriv (a : E d) {b : E d} (hb : b ∈ pos d) :
    HasDerivAt (sqrtVec ∘ AffineMap.lineMap (k := ℝ) (times b b) (times a b))
      ((2:ℝ)⁻¹ • (a - b)) 0 := by
  let L := EuclideanSpace.equiv (Fin d) ℝ
  let f := sqrtVec ∘ AffineMap.lineMap (k := ℝ) (times b b) (times a b)
  let v := (2:ℝ)⁻¹ • (a - b)
  have he : HasDerivAt (fun t => L (f t)) (L v) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    change HasDerivAt (fun t : ℝ => √(t * (a i*b i - b i*b i) + b i*b i))
      ((2:ℝ)⁻¹ * (a i - b i)) 0
    have hh := hb i
    have hd := (((hasDerivAt_id' (0:ℝ)).mul_const (a i*b i - b i*b i)).add_const (b i*b i))
    apply (hd.sqrt (by dsimp; rw [zero_mul,zero_add]; positivity)).congr_deriv
    rw [zero_mul,zero_add,← sq,sqrt_sq hh.le]
    field_simp
  have hp := L.symm.hasFDerivAt.comp_hasDerivAt 0 he
  exact hp

theorem inequality_22 (hc : 0 < c) (h1 : c < 1) {a b : E (n+1)}
    (ha : a ∈ pos (n+1)) (hb : b ∈ pos (n+1)) : 2 * V c (gm a b) ≤ ⟪a,DV c b⟫ := by
  let L := AffineMap.lineMap (k := ℝ) (times b b) (times a b)
  have h0 : L 0 ∈ pos (n+1) := by
    rw [show L 0 = times b b from AffineMap.lineMap_apply_zero _ _]
    exact fun i => mul_pos (hb i) (hb i)
  have h1' : L 1 ∈ pos (n+1) := by
    rw [show L 1 = times a b from AffineMap.lineMap_apply_one _ _]
    exact fun i => mul_pos (ha i) (hb i)
  have he : sqrtVec (L 0) = b := by
    rw [show L 0 = times b b from AffineMap.lineMap_apply_zero _ _]
    ext i
    change √(b i * b i) = b i
    rw [← sq,sqrt_sq (hb i).le]
  have hg := DV_grad hc h1 (show sqrtVec (L 0) ∈ pos (n+1) from he.symm ▸ hb)
  have hd := hg.hasFDerivAt.comp_hasDerivAt 0 (curve_deriv a hb)
  have hr := ((lemma_2_1 n hc h1).comp_affineMap L).slope_le_of_hasDerivAt
    h0 h1' zero_lt_one hd
  rw [slope_def_field] at hr
  change (V c (sqrtVec (L 1)) - V c (sqrtVec (L 0))) / (1-0) ≤
    ⟪DV c (sqrtVec (L 0)),(2:ℝ)⁻¹ • (a - b)⟫ at hr
  rw [show L 1 = times a b from AffineMap.lineMap_apply_one _ _,he,real_inner_smul_right,
    inner_sub_right,real_inner_comm a,real_inner_comm b,euler hc h1 hb] at hr
  change 2 * V c (sqrtVec (times a b)) ≤ _
  linarith only [hr]

end CapillaryBS
