import CapillaryBS.JensenScalar

/-! # Integration of the two supporting inequalities against surface measure -/

noncomputable section
open Real Set MeasureTheory Filter Topology CapillaryLp.Steiner CapillaryBS.Dual
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS.Jensen
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {u : E (n+1)} {h : E (n+1) → ℝ}

def weight (c : ℝ) (u : E (n+1)) := 1-c*z u

def integrand (c : ℝ) (h : E (n+1) → ℝ) (u : E (n+1)) :=
  moment n (weight c u) (h u)

theorem weight_pos (hc : 0 < c) (h1 : c < 1) (hu : u ∈ arc c) :
    0 < weight c u := Polar.weight_pos hc h1 hu.1

theorem weight_cont (c : ℝ) (n : ℕ) : Continuous (weight (n:=n) c) :=
  continuous_const.sub (continuous_const.mul (z_cont n))

theorem integrand_cont (hh : Continuous h) (hp : ∀ u ∈ arc c, 0 < h u) :
    ContinuousOn (integrand c h) (arc c) :=
  ((weight_cont c n).continuousOn.pow (n+2)).div (hh.continuousOn.pow (n+1))
    (fun u hu => pow_ne_zero _ (hp u hu).ne')

theorem self_integrand (hc : 0 < c) (h1 : c < 1) (hu : u ∈ arc c) :
    integrand c (weight c) u = weight c u := by
  rw [integrand,← exp_score n (weight_pos hc h1 hu) (weight_pos hc h1 hu),
    score,sub_self,mul_zero,exp_zero,mul_one]

theorem capIntegral_eq (c : ℝ) (h : E (n+1) → ℝ) :
    capIntegral c h = (∫ u, integrand c h u ∂surface c n) / (n+1:ℝ) := by
  rw [surface_eq]
  rfl

theorem bound_integrand (hc : 0 < c) (h1 : c < 1)
    (hb : capIntegral c h ≤ volume.real (unitCap (n:=n) c)) :
    (∫ u, integrand c h u ∂surface c n) ≤ ∫ u, weight c u ∂surface c n := by
  rw [Polar.volume_unitCap hc h1,capIntegral_eq,capIntegral_eq,
    div_le_div_iff_of_pos_right (by positivity : 0 < (n+1:ℝ))] at hb
  refine le_trans hb (le_of_eq (integral_congr_ae ?_))
  filter_upwards [surface_ae_arc c n] with u hu using self_integrand hc h1 hu

theorem integrated_jensen (hc : 0 < c) (h1 : c < 1)
    (hh : Continuous h) (hp : ∀ u ∈ arc c, 0 < h u)
    (hb : capIntegral c h ≤ volume.real (unitCap (n:=n) c))
    {f g : E (n+1) → ℝ} (hf : ContinuousOn f (arc c)) (hg : ContinuousOn g (arc c))
    {a : ℝ} (ha : 0 < a)
    (hj : ∀ u ∈ arc c, f u ≤ g u + a * (integrand c h u - weight c u) ∧
       (f u = g u + a * (integrand c h u - weight c u) → h u = weight c u)) :
    (∫ u, f u ∂surface c n) ≤ ∫ u, g u ∂surface c n ∧
    ((∫ u, f u ∂surface c n) = ∫ u, g u ∂surface c n → EqOn h (weight c) (arc c)) := by
  let L := fun u => g u + a * (integrand c h u - weight c u)
  have hcL : ContinuousOn L (arc c) :=
    hg.add (continuousOn_const.mul ((integrand_cont hh hp).sub (weight_cont c n).continuousOn))
  have hi {k : E (n+1) → ℝ} (hk : ContinuousOn k (arc c)) : Integrable k (surface c n) :=
    ContinuousOn.integrableOn_compact (compact_arc n c) hk
  have hw := hi (weight_cont c n).continuousOn
  have hr := hi (integrand_cont hh hp)
  have hj' : f ≤ᵐ[surface c n] L := by
    filter_upwards [surface_ae_arc c n] with u hu using (hj u hu).1
  have hfL := integral_mono_ae (hi hf) (hi hcL) hj'
  have hgL : (∫ u, L u ∂surface c n) ≤ ∫ u, g u ∂surface c n := by
    unfold L
    have hiL : Integrable (fun u => a * (integrand c h u - weight c u)) (surface c n) :=
      (hr.sub hw).const_mul a
    rw [integral_add (hi hg) hiL,integral_const_mul,
      integral_sub hr hw]
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (bound_integrand hc h1 hb)))
  refine ⟨hfL.trans hgL,fun he => ?_⟩
  have heL := (integral_eq_iff_of_ae_le (hi hf) (hi hcL) hj').mp
    (le_antisymm hfL (hgL.trans he.ge))
  exact fun u hu => (hj u hu).2 (eqOn_arc hc h1 hf hcL heL hu)

end CapillaryBS.Jensen
