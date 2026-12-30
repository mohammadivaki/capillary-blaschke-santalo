import CapillaryBS.DualBase

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Pointwise ContDiff
namespace CapillaryBS.Oblique
open CapillaryBS.Dual
set_option maxHeartbeats 1500000

variable {n : ℕ} {θ b c t ψ : ℝ}
def arc (n : ℕ) (c : ℝ) : Set (E (n+1)) := {u | ‖u‖ = 1 ∧ c ≤ z u}

def Supports (c : ℝ) (K : Set (E (n+1))) (h : E (n+1) → ℝ) : Prop :=
  ∀ u ∈ arc n c, IsGreatest ((fun x => ⟪x,u⟫) '' K) (h u)

def ell (c : ℝ) (u : E (n+1)) := 1 - c * z u

def ray (c : ℝ) (u : E (n+1)) (r : ℝ) := r • (u - c • axial n)

/-- The capillary polar on p. 2, with ordinary normals u=ζ+cEₙ. -/
def polar (c : ℝ) (h : E (n+1) → ℝ) : Set (E (n+1)) :=
  (fun p : E (n+1) × ℝ => ray c p.1 (p.2 * (ell c p.1 / h p.1))) ''
    (arc n c ×ˢ Icc 0 1)

theorem cos_range (hθ : θ ∈ Ioo (π/2) π) : cos θ ∈ Ioo (-1) 0 :=
  ⟨by
      simpa only [cos_pi] using cos_lt_cos_of_nonneg_of_le_pi
        (show 0 ≤ θ by linarith [hθ.1,pi_pos]) le_rfl hθ.2,
    cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2,pi_pos])⟩

theorem ell_lower (hc : c ∈ Ioo (-1) 0) {u : E (n+1)} (hu : u ∈ arc n c) :
    1 - c^2 ≤ ell c u := by
  unfold ell
  nlinarith only [mul_le_mul_of_nonpos_left hu.2 hc.2.le]

theorem ell_pos (hc : c ∈ Ioo (-1) 0) {u : E (n+1)} (hu : u ∈ arc n c) :
    0 < ell c u :=
  lt_of_lt_of_le (by nlinarith [hc.1,hc.2]) (ell_lower hc hu)

theorem arc_compact (n : ℕ) (c : ℝ) : IsCompact (arc n c) := by
  have he : arc n c = sphere 0 1 ∩ {u : E (n+1) | c ≤ z u} := by
    ext u
    simp [arc]
  rw [he]
  exact (isCompact_sphere _ _).inter_right (isClosed_le continuous_const
    (EuclideanSpace.proj (Fin.last n)).continuous)

variable {h : E (n+1) → ℝ} {u : E (n+1)} {r : ℝ}

theorem polar_compact (hh : Continuous h) (hp : ∀ u ∈ arc n c, 0 < h u) :
    IsCompact (polar c h) := by
  apply ((arc_compact n c).prod isCompact_Icc).image_of_continuousOn
  have hz : Continuous (z : E (n+1) → ℝ) := (EuclideanSpace.proj (Fin.last n)).continuous
  have hl : Continuous (ell c : E (n+1) → ℝ) := continuous_const.sub (continuous_const.mul hz)
  exact (continuousOn_snd.mul ((hl.comp continuous_fst).continuousOn.div
    (hh.comp continuous_fst).continuousOn (fun p (h : p ∈ arc n c ×ˢ Icc (0:ℝ) 1) => (hp p.1 h.1).ne'))).smul
    (continuous_fst.sub continuous_const).continuousOn

theorem ray_mem (hc : c ∈ Ioo (-1) 0) (hu : u ∈ arc n c) (hp : 0 < h u)
    (hr : 0 ≤ r) (hle : r * h u ≤ ell c u) : ray c u r ∈ polar c h := by
  have he := div_pos (ell_pos hc hu) hp
  refine ⟨(u,r / (ell c u / h u)), ⟨hu, div_nonneg hr he.le, ?_⟩, ?_⟩
  · rw [div_le_one he]
    exact (le_div_iff₀ hp).mpr hle
  · simp only [div_mul_cancel₀ _ he.ne']

theorem ray_eq {u v : E (n+1)} {r s : ℝ} (hc : c ∈ Ioo (-1) 0)
    (hu : u ∈ arc n c) (hv : v ∈ arc n c) (hr : 0 < r) (hs : 0 < s)
    (he : ray c u r = ray c v s) : r = s ∧ u = v := by
  have hle (x y : E (n+1)) (a d : ℝ) (hx : x ∈ arc n c) (hy : y ∈ arc n c)
      (hd : 0 < d) (he : ray c x a = ray c y d) : a ≤ d := by
    apply le_of_mul_le_mul_right _ (ell_pos hc hx)
    have hi := congrArg (fun w => ⟪w,x⟫) he
    simp only [ray,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,
      ax_inner,hx.1,one_pow] at hi
    rw [ell,hi]
    have h := real_inner_le_norm y x
    rw [hx.1,hy.1,one_mul] at h
    exact mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) hd.le
  have d := le_antisymm (hle u v r s hu hv hs he) (hle v u s r hv hu hr he.symm)
  subst s
  exact ⟨rfl,sub_left_inj.mp (smul_right_injective _ hr.ne' he)⟩

end CapillaryBS.Oblique
