import CapillaryBS.Polar
import CapillaryBS.Body

/-! # Equality almost everywhere on the spherical cap

Surface measure is positive on every nonempty open subset of the sphere.
The strict cap is dense in the closed cap, including at the rim.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology CapillaryLp.Steiner CapillaryBS.Dual
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS.Jensen
set_option maxHeartbeats 1300000
variable {n : ℕ} {c : ℝ} {u : E (n+1)} {h : E (n+1) → ℝ}

def arc (c : ℝ) : Set (E (n+1)) := {u | ‖u‖ = 1 ∧ c ≤ z u}

def surface (c : ℝ) (n : ℕ) := (angular (E (n+1))).restrict (arc c)

theorem compact_arc (n : ℕ) (c : ℝ) : IsCompact (arc (n:=n) c) := by
  have he : arc c = Metric.sphere (0 : E (n+1)) 1 ∩ {u | c ≤ z u} := by
    ext x; simp [arc]
  rw [he]
  exact (isCompact_sphere _ _).inter_right (isClosed_le continuous_const (z_cont n))

theorem surface_eq (c : ℝ) (n : ℕ) :
    surface c n = (angular (E (n+1))).restrict {u | c ≤ z u} := by
  apply Measure.restrict_congr_set
  filter_upwards [angular_sphere] with u hu
  simp [arc,hu]

theorem surface_ae_arc (c : ℝ) (n : ℕ) : ∀ᵐ u ∂surface c n, u ∈ arc c :=
  ae_restrict_mem (compact_arc n c).measurableSet

theorem arc_closure (hc : 0 < c) (h1 : c < 1) : arc (n:=n) c ⊆
    closure {u | ‖u‖ = 1 ∧ c < z u} := by
  intro u hu
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := ε/3
  have ht : 0 < t := by unfold t; positivity
  let v := u + t • axial n
  have hz : z v = z u + t := by unfold v; rw [z_add,z_smul,axis_z,mul_one]
  have hp : 0 < ‖v‖ := norm_pos_z (by rw [hz]; linarith only [hu.2,hc,ht])
  have hd : ‖u-v‖ = t := by
    unfold v
    rw [sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,norm_smul,axis_norm,mul_one,
      Real.norm_of_nonneg ht.le]
  have hs := abs_norm_sub_norm_le u v
  rw [hd,hu.1] at hs
  have he : ‖unit v‖ = 1 := norm_unit (norm_pos_iff.mp hp)
  refine ⟨unit v,⟨he,?_⟩,?_⟩
  · rw [CapillaryLp.Steiner.unit,z_smul,← div_eq_inv_mul,lt_div_iff₀ hp,hz]
    linarith only [hu.2,mul_le_mul_of_nonneg_left (abs_le.mp hs).1 hc.le,
      mul_lt_of_lt_one_left ht h1]
  · have hh : dist v (unit v) = |1-‖v‖| := by
      rw [dist_comm,dist_eq_norm,show unit v - v = (1-‖v‖) • unit v by
        rw [sub_smul,one_smul,norm_smul_unit],norm_smul,he,Real.norm_eq_abs,mul_one]
    apply lt_of_le_of_lt (dist_triangle u v _)
    rw [dist_eq_norm u v,hd,hh]
    have ht' : 3*t = ε := by unfold t; ring
    linarith only [ht',ht,hs]

theorem eqOn_arc (hc : 0 < c) (h1 : c < 1) {f g : E (n+1) → ℝ}
    (hf : ContinuousOn f (arc c)) (hg : ContinuousOn g (arc c))
    (ha : f =ᵐ[surface c n] g) : EqOn f g (arc c) := by
  apply Set.EqOn.of_subset_closure (s:={u : E (n+1) | ‖u‖ = 1 ∧ c < z u}) _ hf hg (fun _ hx => ⟨hx.1,hx.2.le⟩) (arc_closure hc h1)
  let U := {x : Metric.sphere (0:E (n+1)) 1 | c < z (x : E (n+1))}
  have ho : IsOpen U := isOpen_lt continuous_const ((z_cont n).comp continuous_subtypeVal)
  have hs : MapsTo (Subtype.val : Metric.sphere (0:E (n+1)) 1 → E (n+1)) U (arc c) :=
    fun x hx => ⟨by simp,le_of_lt hx⟩
  rw [surface,angular,Measure.restrict_map measurable_subtypeVal
    (compact_arc n c).measurableSet] at ha
  have hfg : (f ∘ Subtype.val) =ᵐ[(volume : Measure (E (n+1))).toSphere.restrict U]
      (g ∘ Subtype.val) :=
    ae_restrict_of_ae_restrict_of_subset hs (ae_of_ae_map measurable_subtypeVal.aemeasurable ha)
  have h := Measure.eqOn_open_of_ae_eq hfg ho
    (hf.comp continuous_subtypeVal.continuousOn hs)
    (hg.comp continuous_subtypeVal.continuousOn hs)
  intro x hx
  exact h (show (⟨x,by simpa using hx.1⟩ : Metric.sphere (0:E (n+1)) 1) ∈ U from hx.2)

theorem unitCap_volume_pos (n : ℕ) (hc : 0 < c) (h1 : c < 1) :
    0 < volume.real (unitCap (n:=n) c) := by
  let r := (1-c)/2
  have hr : 0 < r := by unfold r; linarith
  have hn : unitCap c ∈ 𝓝 (r • axial n) := by
    have hz : 0 < z (r • axial n) := by rw [z_smul,axis_z,mul_one]; exact hr
    have he : ‖r • axial n + c • axial n‖ < 1 := by
      rw [← add_smul,norm_smul,axis_norm,mul_one,Real.norm_of_nonneg (by positivity)]
      unfold r
      linarith
    have hh : Continuous (fun x => ‖x+c • axial n‖) := by fun_prop
    filter_upwards [(z_cont n).continuousAt.eventually (lt_mem_nhds hz),
      hh.continuousAt.eventually (gt_mem_nhds he)] with x hx hx' using ⟨hx.le,hx'.le⟩
  have hs : unitCap c ⊆ Metric.closedBall (-(c • axial n)) 1 := by
    intro x hx
    rw [Metric.mem_closedBall,dist_eq_norm,sub_neg_eq_add]
    exact hx.2
  exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume hn).ne'
    (lt_of_le_of_lt (measure_mono hs) (isCompact_closedBall _ _).measure_lt_top).ne

end CapillaryBS.Jensen
