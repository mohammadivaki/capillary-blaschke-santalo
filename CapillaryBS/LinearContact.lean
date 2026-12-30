import CapillaryBS.LinearNormals

/-! # The contact angle condition in Lemma 2.4 -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

/-- At a point of the contact line the supporting normals form a cone.
The diagonal map preserves the downward vertical ray and transports
the other boundary ray by its inverse transpose. -/
theorem diag_contact (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (a : E (n+1)) (ha : ∀ i, 0 < a i)
    (he : (solid (Real.tan θ) u : Set (E (n+1))) = diag a '' unitCap (Real.cos θ))
    (v : E (n+1)) (hv : ‖v‖ = 1) (hz : z v = Real.cos θ) :
    z (diag (WithLp.toLp 2 (fun i => (a i)⁻¹)) v) =
      Real.cos θ * ‖diag (WithLp.toLp 2 (fun i => (a i)⁻¹)) v‖ := by
  let R := Real.tan θ
  let d := diag (WithLp.toLp 2 (fun i => (a i)⁻¹)) v
  have ha' : 0 < z a := ha (Fin.last n)
  have hd : 0 < z d := by
    change 0 < (z a)⁻¹ * z v
    exact mul_pos (inv_pos.mpr ha') (hz.symm ▸ hθ.cos_pos)
  have hid : diag a d = v := by
    ext i
    exact mul_inv_cancel_left₀ (ha i).ne' (v i)
  have hv' : v ∈ normalCap n R :=
    (mem_normalCap hθ).mpr ⟨hv, ((height_last v).trans hz).ge⟩
  obtain ⟨x,hx,hxv⟩ := hv'
  have hrim := (boundary_direction hθ x).mp ((congrArg z hxv).trans hz)
  let q := position (model R) x
  have hK := model_cap n R
  have hq : v ∈ supportingNormals (solid R (model R)) q := by
    rw [← hxv]
    simpa using tilted_support hn hθ.tan_pos hK hx (a:=1) (b:=0) zero_le_one le_rfl
      (fun _ => hrim)
  rw [← model_eq_unitCap hn hθ] at he
  have hA : d ∈ supportingNormals (solid R u) (diag a q) := by
    rw [diag_normals he hq.1,hid]
    exact hq
  have hground : z (diag a q) = 0 := by
    change z a * z (position (model R) x) = 0
    rw [z,z, ← height_last (position _ _),position_vertical,height_boundary hK.robin hrim,mul_zero]
  obtain ⟨y,hy,hy',s,t,hs,ht,hd'⟩ := at_rim hn hθ.tan_pos hu hA hd hground
  have hyA : direction y ∈ supportingNormals (solid R u) (diag a q) := by
    rw [hy']
    simpa using tilted_support hn hθ.tan_pos hu (mem_disk.mpr hy.le)
      (a:=1) (b:=0) zero_le_one le_rfl (fun _ => hy)
  have hcone := (diag_normals he hq.1).mp hyA
  change diag a (direction y) ∈ supportingNormals (solid R (model R)) (position (model R) x)
    at hcone
  rw [rim_normal_cone hn hθ.tan_pos hK hrim] at hcone
  obtain ⟨l,m,_,hm,hv'⟩ := hcone
  rw [hxv] at hv'
  have hzero : t = 0 := by
    apply no_vertical_term hθ hv hz (l:=l) hs ht hm ha'
    have h := hid.symm
    rw [hd',map_sub,map_smul,map_smul,hv',diag_vertical] at h
    exact h
  change z d = Real.cos θ * ‖d‖
  rw [hd',hzero,zero_smul,sub_zero,norm_smul,Real.norm_of_nonneg hs.le,direction_unit,mul_one]
  change s * z (direction y) = _
  rw [(boundary_direction hθ y).mpr hy,mul_comm]

end CapillaryBS.Linear
