import CapillaryBS.LinearVolume

/-! # The polar volume of the varied hypersurface -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

def density (R : ℝ) (x : E n) := model R x * (Hess w x).det

theorem density_cont (n : ℕ) (R : ℝ) : ContinuousOn (density (n:=n) R) (disk n R) := by
  have hd : ContinuousOn (fun x : E n => (Hess w x).det) (disk n R) := by
    simpa only [md_top] using md_cont (w_reg n R).Hess_cont (w_reg n R).Hess_cont n
  exact (model_cap n R).reg.cont.mul hd

def moment (R : ℝ) (f : E n → ℝ) : ℝ :=
  ∫ x in disk n R, density R x * f x

def weighted (R : ℝ) (f g : E n → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x in disk n R, g x * ((1+t*f x)^k)⁻¹

def dual (R : ℝ) (f : E n → ℝ) (t : ℝ) : ℝ :=
  weighted R f (density R) (n+1) t / (n+1:ℝ)

def dual' (R : ℝ) (f : E n → ℝ) (t : ℝ) : ℝ :=
  -weighted R f (density R * f) (n+2) t

theorem dual_formula (hR : 0 < R) (f : E n → ℝ) (t : ℝ) :
    polar R (model R + t • (model R * f)) = dual R f t := by
  unfold polar dual weighted
  let G (x : E n) := (model R x / (model R + t • (model R * f) : E n → ℝ) x) ^ (n+1) * ell R x
  rw [translated_integral n R G]
  congr 1
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x _ => ?_
  have hdiv : model R x / (model R + t • (model R * f) : E n → ℝ) x = (1 + t * f x)⁻¹ := by
    rw [show (model R + t • (model R * f) : E n → ℝ) x = model R x * (1+t*f x) by
      simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]; ring,
      div_mul_eq_div_div,div_self (model_pos hR x).ne',one_div]
  unfold G
  rw [hdiv,inv_pow,sphericalDensity,ell,support,density]
  have hw := (w_pos x).ne'
  field_simp

theorem dual_zero (R : ℝ) (f : E n → ℝ) : dual R f 0 = vol R (model (n:=n) R) := by
  simp [dual,weighted,vol,density]

theorem vol'_zero (R : ℝ) (f : E n → ℝ) :
    vol' R (model R) (model R * f) = moment R f := by
  unfold vol' moment density
  simp_rw [Pi.mul_apply,Hess_model,mul_right_comm (model R _) (f _)]

theorem dual'_zero (R : ℝ) (f : E n → ℝ) : dual' R f 0 = -moment R f := by
  simp [dual',weighted,moment]

theorem inv_pow_deriv (k : ℕ) (b c t : ℝ) (h : 0 < 1+t*b) :
    HasDerivAt (fun s : ℝ => c * ((1+s*b)^(k+1))⁻¹)
      (-((k:ℝ)+1) * ((c * b) * ((1+t*b)^(k+2))⁻¹)) t := by
  have hf : HasDerivAt (fun s : ℝ => 1+s*b) b t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const b).const_add 1)
  have he := ((hf.fun_pow (k+1)).fun_inv (pow_ne_zero _ h.ne')).const_mul c
  convert he using 1
  simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
  field_simp

set_option maxHeartbeats 800000 in
theorem weighted_deriv {g : E n → ℝ} (hf : C2 R f) (hg : ContinuousOn g (disk n R))
    (k : ℕ) {t : ℝ} (ht : ∀ᶠ s in 𝓝 t, ∀ x ∈ disk n R, 0 < 1+s*f x) :
    HasDerivAt (weighted R f g (k+1))
      (-((k:ℝ)+1) * weighted R f (g * f) (k+2) t) t := by
  let S := {s : ℝ | ∀ x ∈ disk n R, 0 < 1+s*f x}
  let F (s : ℝ) (x : E n) := g x * ((1+s*f x)^(k+1))⁻¹
  let G (s : ℝ) (x : E n) := -((k:ℝ)+1) * (g x * f x * ((1+s*f x)^(k+2))⁻¹)
  have hc : ContinuousOn (fun p : ℝ × E n => 1+p.1*f p.2) (S ×ˢ disk n R) :=
    continuousOn_const.add (continuous_fst.continuousOn.mul (lift_cont hf.cont))
  have hi (m : ℕ) : ContinuousOn (fun p : ℝ × E n => ((1+p.1*f p.2)^m)⁻¹) (S ×ˢ disk n R) :=
    (hc.pow m).inv₀ (fun p hp => pow_ne_zero m (hp.1 p.2 hp.2).ne')
  have hF : ContinuousOn F.uncurry (S ×ˢ disk n R) := (lift_cont hg).mul (hi (k+1))
  have hG : ContinuousOn G.uncurry (S ×ˢ disk n R) :=
    continuousOn_const.mul (((lift_cont hg).mul (lift_cont hf.cont)).mul (hi (k+2)))
  have he := integral_deriv (s:=S) (a:=t) ht hF hG
    (fun s hs x hx => inv_pow_deriv k (f x) (g x) s (hs x hx))
  unfold G at he
  rw [integral_const_mul] at he
  exact he

theorem weights_positive (hf : C2 R f) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ disk n R, 0 < 1+t*f x := by
  refine (disk_compact n R).eventually_forall_of_forall_eventually ?_
  intro x hx
  have hc : ContinuousAt (fun p : ℝ × E n => 1 + p.1 * f p.2) (0,x) :=
    continuousAt_const.add (continuousAt_fst.mul ((hf _ hx).continuousAt.comp continuousAt_snd))
  exact hc.eventually (lt_mem_nhds (by simp))

theorem dual_deriv (hf : C2 R f) :
    ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (dual R f) (dual' R f t) t := by
  filter_upwards [eventually_eventually_nhds.mpr (weights_positive hf)] with t ht
  have he := (weighted_deriv hf (density_cont n R) n ht).div_const (n+1:ℝ)
  rw [neg_mul,neg_div,mul_div_cancel_left₀ _ (by positivity)] at he
  exact he

theorem dual_second (hf : C2 R f) :
    HasDerivAt (dual' R f) (((n:ℝ)+2) * moment R (fun x => f x ^ 2)) 0 := by
  have he := (weighted_deriv hf ((density_cont n R).mul hf.cont) (n+1) (weights_positive hf)).neg
  have hval : weighted R f ((density R * f) * f) (n+1+2) 0 = moment R (fun x => f x ^ 2) := by
    simp [weighted,moment,pow_two,mul_assoc]
  rw [hval,neg_mul,neg_neg,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring] at he
  exact he

end CapillaryBS.Linear
