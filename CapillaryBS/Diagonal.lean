import CapillaryBS.Model

/-! # The diagonal map in the equality argument on p. 9 -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
namespace CapillaryBS
set_option maxHeartbeats 1400000
variable {d n : ℕ} {c : ℝ}

variable {K : ConvexBody (E (n+1))}

theorem extend_pos {f g : E d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ x y : E d, (∀ i, |x i|=|y i|) → f x = f y)
    (ht : ∀ x y : E d, (∀ i, |x i|=|y i|) → g x = g y)
    (he : ∀ x ∈ pos d, f x = g x) (x : E d) : f x = g x := by
  let v : E d := WithLp.toLp 2 (fun i => |x i|)
  have hv : ∀ i, |x i| = |v i| := fun i => (abs_abs _).symm
  rw [hs x v hv,ht x v hv]
  let F (t : ℝ) : E d := v + t • ex 0
  have H : Continuous F := by unfold F; fun_prop
  suffices h : f (F 0) = g (F 0) by simpa [F] using h
  apply tendsto_nhds_unique ((hf.comp H).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:ℝ)) _)
  apply ((hg.comp H).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact (he (F t) fun i => add_pos_of_nonneg_of_pos (abs_nonneg (x i))
    (mul_pos (show 0 < t from ht') (ex_pos 0 i))).symm

theorem diagonal_gauge (hc : 0 < c) (h1 : c < 1)
    (h0 : (0:E (n+1)) ∈ interior (K:Set _)) (hs : Unconditional K)
    {w : E (n+1)} (he : ∀ x ∈ pos (n+1), potential K x = V c (diag (ex w) x))
    (x : E (n+1)) :
    gauge (K : Set (E (n+1))) x =
      gauge (lens n hc h1 : Set (E (n+1))) (diag (ex w) x) := by
  have hC := lens_center n hc h1
  apply extend_pos (body_gauge_cont h0) ((body_gauge_cont hC).comp (diag (ex w)).continuous)
    (fun _ _ h => hs.gauge_eq h0 h) _ _ x
  · intro a b h
    apply (lens_unconditional n hc h1).gauge_eq hC
    intro i
    rw [diag_apply,diag_apply,abs_mul,abs_mul,h]
  · intro a ha
    have H := he a ha
    rw [← potential_model n hc h1,potential,potential] at H
    exact (sq_eq_sq₀ (gauge_nonneg _) (gauge_nonneg _)).mp (by
      linarith)

theorem diag_cancel (w x : E d) : diag (ex w) (diag (ex (-w)) x) = x := by
  ext i
  change exp (w i) * (exp (-w i) * x i) = _
  rw [exp_neg,mul_inv_cancel_left₀ (exp_pos _).ne']

theorem diag_cancel' (w x : E d) : diag (ex (-w)) (diag (ex w) x) = x := by
  simpa using diag_cancel (-w) x

theorem equality_body (hc : 0 < c) (h1 : c < 1)
    (h0 : (0:E (n+1)) ∈ interior (K:Set _)) (hs : Unconditional K)
    {w : E (n+1)} (he : ∀ x ∈ pos (n+1), potential K x = V c (diag (ex w) x)) :
    (K : Set (E (n+1))) = diag (ex (-w)) '' (lens n hc h1 : Set (E (n+1))) := by
  ext x
  change x ∈ K ↔ _
  rw [← gauge_mem_iff h0,diagonal_gauge hc h1 h0 hs he, gauge_mem_iff (lens_center n hc h1)]
  refine ⟨fun h => ⟨diag (ex w) x,h,diag_cancel' _ _⟩,?_⟩
  rintro ⟨y,hy,rfl⟩
  rwa [diag_cancel]

theorem equality_upper (hc : 0 < c) (h1 : c < 1)
    (h0 : (0:E (n+1)) ∈ interior (K:Set _)) (hs : Unconditional K)
    {w : E (n+1)} (he : ∀ x ∈ pos (n+1), potential K x = V c (diag (ex w) x)) :
    {x | x ∈ K ∧ 0 ≤ z x} = diag (ex (-w)) '' unitCap c := by
  rw [← lens_upper n hc h1]
  ext x
  change (x ∈ (K : Set (E (n+1))) ∧ 0 ≤ z x) ↔ _
  rw [equality_body hc h1 h0 hs he]
  have hz (y : E (n+1)) : 0 ≤ z (diag (ex (-w)) y) ↔ 0 ≤ z y :=
    mul_nonneg_iff_of_pos_left (ex_pos (-w) (Fin.last n))
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,h⟩
    exact ⟨y,⟨hy,(hz y).mp h⟩,rfl⟩
  · rintro ⟨y,⟨hy,h⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,(hz y).mpr h⟩

end CapillaryBS
