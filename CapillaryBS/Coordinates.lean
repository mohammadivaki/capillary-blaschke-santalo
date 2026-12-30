import CapillaryBS.Basic

/-! # Diagonal maps and logarithmic coordinates in the positive orthant -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

def diag (a : E d) : E d →L[ℝ] E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (a i) • EuclideanSpace.proj i)

@[simp] theorem diag_apply (a x : E d) (i : Fin d) : diag a x i = a i * x i := rfl

theorem diag_det (a : E d) : (diag a).det = ∏ i, a i := by
  let B := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  change LinearMap.det (diag a).toLinearMap = _
  rw [← LinearMap.det_toMatrix B]
  have h : LinearMap.toMatrix B B (diag a).toLinearMap = Matrix.diagonal a.ofLp := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change diag a (EuclideanSpace.basisFun (Fin d) ℝ j) i = _
    rw [diag_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single,PiLp.single_apply,
      Matrix.diagonal_apply]
    split_ifs with h <;> simp_all
  rw [h,Matrix.det_diagonal]

def ex (x : E d) : E d := WithLp.toLp 2 (fun i => Real.exp (x i))

def total (x : E d) := ∑ i, x i

theorem ex_pos (x : E d) : ex x ∈ pos d := fun _ => exp_pos _

theorem ex_bij (d : ℕ) : BijOn ex univ (pos d) := by
  refine ⟨fun x _ => ex_pos x,?_,?_⟩
  · intro x _ y _ h
    ext i
    exact Real.exp_injective (congrArg (fun z : E d => z i) h)
  · intro y hy
    refine ⟨WithLp.toLp 2 (fun i => Real.log (y i)),mem_univ _,?_⟩
    ext i
    exact Real.exp_log (hy i)

theorem ex_deriv (x : E d) : HasFDerivAt ex (diag (ex x)) x := by
  have h := hasFDerivAt_pi.mpr (fun i : Fin d =>
    ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt (x := x)).exp)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp x h

theorem ex_continuous : Continuous (ex : E d → E d) :=
  continuous_iff_continuousAt.mpr fun x => (ex_deriv x).continuousAt

theorem total_continuous : Continuous (total : E d → ℝ) :=
  continuous_finsetSum _ fun i _ => (EuclideanSpace.proj i).continuous

def weight (f : E d → ℝ) (x : E d) := Real.exp (-f (ex x) + total x)

theorem integral_weight (f : E d → ℝ) :
    (∫ x, weight f x) = ∫ y in pos d, Real.exp (-f y) := by
  rw [← (ex_bij d).image_eq,integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun x _ => (ex_deriv x).hasFDerivWithinAt) (ex_bij d).injOn,
    setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with x
  rw [weight,exp_add,mul_comm,smul_eq_mul,diag_det,total,exp_sum]
  exact congrArg (fun z => z * Real.exp (-f (ex x)))
    (abs_of_pos (Finset.prod_pos fun i _ => exp_pos (x i))).symm

end CapillaryBS
