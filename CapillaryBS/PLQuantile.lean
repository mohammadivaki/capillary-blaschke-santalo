import CapillaryBS.PLCuts

/-! # Quantiles of a projection in logarithmic mass coordinates -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology
namespace CapillaryBS.PL
set_option maxHeartbeats 1300000

variable {d : ℕ} {f g h : E d → ℝ}

variable {e : E d} {a b : ℝ}

/-- The cutting level with logarithmic mass fraction t. -/
def q (f : E d → ℝ) (e : E d) (t : ℝ) : ℝ :=
  Function.invFun (mass f e) ((∫ x, f x) * Real.exp t)

theorem Density.q_mass (F : Density f) (he : e ≠ 0) (ha : a < 0) :
    mass f e (q f e a) = (∫ x, f x) * Real.exp a := by
  let m := (∫ x, f x) * Real.exp a
  have hm : 0 < m := mul_pos F.mass_pos (Real.exp_pos _)
  have hm' : m < ∫ x, f x := mul_lt_of_lt_one_right F.mass_pos (Real.exp_lt_one_iff.mpr ha)
  obtain ⟨x,hx⟩ := ((F.lower e).eventually_lt_const hm).exists
  obtain ⟨y,hy⟩ := ((F.upper e).eventually_const_lt hm').exists
  have hxy := (F.mono he).lt_iff_lt.mp (hx.trans hy)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc hxy.le (F.cont_mass he).continuousOn
    (show m ∈ Icc (mass f e x) (mass f e y) from ⟨hx.le,hy.le⟩)
  exact Function.invFun_eq ⟨t,ht⟩

theorem Density.q_cont (F : Density f) (he : e ≠ 0) (ha : a < 0) :
    ContinuousAt (q f e) a := by
  have ht : Tendsto (fun u => mass f e (q f e u)) (𝓝 a) (𝓝 (mass f e (q f e a))) := by
    rw [F.q_mass he ha]
    apply ((Real.continuous_exp.tendsto a).const_mul (∫ x, f x)).congr'
    filter_upwards [gt_mem_nhds ha] with u hu
    exact (F.q_mass he hu).symm
  apply tendsto_order.mpr
  constructor
  · intro y hy
    filter_upwards [ht.eventually_const_lt (F.mono he hy)] with x hx
    exact (F.mono he).lt_iff_lt.mp hx
  · intro y hy
    filter_upwards [ht.eventually_lt_const (F.mono he hy)] with x hx
    exact (F.mono he).lt_iff_lt.mp hx

theorem Density.q_onto (F : Density f) (he : e ≠ 0) (x : ℝ) :
    ∃ a < (0:ℝ), q f e a = x := by
  have hp : 0 < mass f e x :=
    lt_of_le_of_lt (le_of_tendsto (F.lower e)
        ((eventually_le_atBot (x-1)).mono fun _ ht => (F.mono he).monotone ht))
      (F.mono he (sub_lt_self _ one_pos))
  have hl : mass f e x < ∫ y, f y :=
    lt_of_lt_of_le (F.mono he (lt_add_one x))
      (ge_of_tendsto (F.upper e) ((eventually_ge_atTop (x+1)).mono
        fun _ ht => (F.mono he).monotone ht))
  have hδ := div_pos hp F.mass_pos
  have hδ' := Real.log_neg hδ ((div_lt_one F.mass_pos).mpr hl)
  refine ⟨_,hδ',(F.mono he).injective ?_⟩
  rw [F.q_mass he hδ',Real.exp_log hδ,mul_div_cancel₀ _ F.mass_pos.ne']

end CapillaryBS.PL
