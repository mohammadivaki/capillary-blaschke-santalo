import CapillaryBS.DualBase

/-! # The angular parameter of Lemma 2.3, pp. 6–7

The contact angle has cosine c and sine s. The auxiliary angle φ
parametrizes each ray in the open orthant by its horizontal and
vertical components.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Dual
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {x y : E (n+1)}

def hor (x : E (n+1)) := x - z x • axial n

theorem z_hor (x : E (n+1)) : z (hor x) = 0 := by
  rw [hor,z_sub,z_smul,axis_z,mul_one,sub_self]

theorem hor_sq (x : E (n+1)) : ‖hor x‖ ^ 2 = ‖x‖^2 - z x^2 := by
  rw [hor,norm_sub_sq_real,real_inner_smul_right,inner_ax,norm_ax_sq]
  ring

theorem gauge_relation (hc : 0 < c) (h1 : c < 1) (hx : 0 < z x) :
    (1-c^2) * gaugeC c x = c*z x + root c x := by
  rw [gaugeC,abs_of_pos hx,mul_div_cancel₀ _ (sin_sq_pos hc h1).ne']

theorem z_DV (c : ℝ) (x : E (n+1)) :
    z (DV c x) = gaugeC c x / root c x * (z x + c * gaugeC c x) := by
  rw [DV,z_smul,z_add,z_smul,axis_z,mul_one]

namespace Angles

variable {φ r : ℝ}

def s (c : ℝ) := Real.sqrt (1-c^2)

def slope (c φ : ℝ) := s c * sin φ / (c+cos φ)

def angle (c : ℝ) (x : E (n+1)) := arccos (z x / root c x)

theorem s_pos (hc : 0 < c) (h1 : c < 1) : 0 < s c :=
  Real.sqrt_pos.mpr (sin_sq_pos hc h1)

theorem s_sq (hc : 0 < c) (h1 : c < 1) : s c ^ 2 = 1-c^2 :=
  Real.sq_sqrt (sin_sq_pos hc h1).le

theorem quadrant_cos (hφ : φ ∈ Ioo 0 (π/2)) : 0 < cos φ :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hφ.1,hφ.2⟩

theorem quadrant_sin (hφ : φ ∈ Ioo 0 (π/2)) : 0 < sin φ :=
  sin_pos_of_pos_of_lt_pi hφ.1 (hφ.2.trans (half_lt_self pi_pos))

theorem quadrant (hφ : φ ∈ Icc 0 (π/2)) : φ ∈ Icc (-(π/2)) (π/2) :=
  ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hφ.1,hφ.2⟩

theorem slope_strictMono (hc : 0 < c) (h1 : c < 1) :
    StrictMonoOn (slope c) (Icc 0 (π/2)) := by
  intro t ht u hu htu
  have hs := s_pos hc h1
  have ht' : 0 < c + cos t := add_pos_of_pos_of_nonneg hc
    (cos_nonneg_of_mem_Icc (quadrant ht))
  have hu' : 0 < c + cos u := add_pos_of_pos_of_nonneg hc
    (cos_nonneg_of_mem_Icc (quadrant hu))
  have htu' := strictMonoOn_sin (quadrant ht) (quadrant hu) htu
  have huπ := hu.2.trans (half_le_self pi_pos.le)
  have hc' := strictAntiOn_cos (show t ∈ Icc 0 π from ⟨ht.1,htu.le.trans huπ⟩)
    (show u ∈ Icc 0 π from ⟨hu.1,huπ⟩) htu
  exact lt_of_lt_of_le ((div_lt_div_iff_of_pos_right ht').mpr
    (mul_lt_mul_of_pos_left htu' hs))
    (div_le_div_of_nonneg_left (mul_nonneg hs.le (sin_nonneg_of_nonneg_of_le_pi hu.1 huπ))
      hu' (add_le_add_right hc'.le c))

theorem slope_range (hc : 0 < c) (h1 : c < 1) :
    slope c '' Ioo 0 (π/2) = Ioo 0 (s c / c) := by
  have ht : ContinuousOn (slope c) (Icc 0 (π/2)) :=
    (continuousOn_const.mul continuous_sin.continuousOn).div
      (continuousOn_const.add continuous_cos.continuousOn)
      (fun _ hx => (add_pos_of_pos_of_nonneg hc
        (cos_nonneg_of_mem_Icc (quadrant hx))).ne')
  rw [ht.image_Ioo_of_strictMonoOn pi_div_two_pos.le (slope_strictMono hc h1)]
  simp [slope]

theorem hor_pos (hn : 0 < n) (hx : x ∈ pos (n+1)) : 0 < ‖hor x‖ := by
  let i : Fin (n+1) := (⟨0,hn⟩ : Fin n).castSucc
  have hi : i ≠ Fin.last n := Fin.castSucc_ne_last _
  have he : axial n i = 0 := by simp [axial,EuclideanSpace.single,hi]
  have hp : 0 < hor x i := by
    change 0 < x i - z x * axial n i
    rw [he,mul_zero,sub_zero]
    exact hx i
  apply norm_pos_iff.mpr
  intro hh
  rw [hh] at hp
  exact lt_irrefl (0:ℝ) hp

theorem root_angle (hc : 0 < c) (h1 : c < 1) (x : E (n+1)) :
    root c x ^ 2 = z x ^ 2 + (s c * ‖hor x‖)^2 := by
  rw [root_sq hc h1,mul_pow,hor_sq,s_sq hc h1]
  ring

theorem angle_data (hc : 0 < c) (h1 : c < 1) (hn : 0 < n) (hx : x ∈ pos (n+1)) :
    angle c x ∈ Ioo 0 (π/2) ∧ z x = root c x * cos (angle c x) ∧
    ‖hor x‖ = root c x * sin (angle c x) / s c := by
  have hz : 0 < z x := hx _
  have hr := root_pos hc h1 (norm_pos_z hz)
  have hs := s_pos hc h1
  have hh := hor_pos hn hx
  have ha : z x / root c x < 1 := by
    rw [div_lt_one hr,← sq_lt_sq₀ hz.le hr.le,root_angle hc h1]
    exact lt_add_of_pos_right _ (by positivity)
  have hp := div_pos hz hr
  have hφ : angle c x ∈ Ioo 0 (π/2) :=
    ⟨arccos_pos.mpr ha,arccos_lt_pi_div_two.mpr hp⟩
  have he : z x = root c x * cos (angle c x) := by
    rw [angle,cos_arccos (by linarith only [hp]) ha.le,mul_div_cancel₀ _ hr.ne']
  refine ⟨hφ,he,?_⟩
  have ht := quadrant_sin hφ
  rw [eq_div_iff hs.ne']
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have hg := root_angle hc h1 x
  rw [he] at hg
  linear_combination -hg - root c x ^ 2 * sin_sq_add_cos_sq (angle c x)

theorem slope_criterion (hc : 0 < c) (h1 : c < 1) (hz : 0 < z y) :
    ‖hor y‖ / z y < s c / c ↔ c*‖y‖ < z y := by
  have hs := s_pos hc h1
  rw [div_lt_div_iff₀ hz hc,← sq_lt_sq₀ (by positivity) (by positivity),
    ← sq_lt_sq₀ (show 0 ≤ c * ‖y‖ by positivity) hz.le,
    mul_pow,mul_pow,mul_pow,s_sq hc h1,hor_sq]
  constructor <;> intro h <;> linarith only [h]

end Angles
end CapillaryBS.Dual
