import CapillaryBS.LinearHessian
import CapillaryBS.Statement
import CapillaryLp.StandardFrame
import CapillaryLp.ReflectedWeight
import CapillaryLp.EuclideanParallel

/-! # Reflection of the capillary body in the supporting hyperplane -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace CapillaryBS.Linear
open CapillaryLp

variable {n : ℕ} {R θ : ℝ} {u v f : E n → ℝ} {x : E n}

open Double

def flip (P : Fin n → Prop) (q : E n) : E n := by
  classical
  exact WithLp.toLp 2 (fun i => if P i then q i else -q i)

theorem flip_apply (P : Fin n → Prop) [DecidablePred P] (q : E n) (i : Fin n) :
    flip P q i = if P i then q i else -q i := by
  simp [flip]

theorem flip_abs (P : Fin n → Prop) (q : E n) (i : Fin n) :
    |flip P q i| = |q i| := by
  classical
  rw [flip_apply]
  split <;> simp

theorem flip_inner (P : Fin n → Prop) (q r : E n) :
    ⟪flip P q,r⟫ = ⟪q,flip P r⟫ := by
  classical
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flip_apply,flip_apply]
  split <;> simp

theorem flip_ambient (P : Fin (n+1) → Prop) [DecidablePred P] (p : Space n) :
    flip P (ambient n p) = ambient n
      (flip (fun i : Fin n => P i.castSucc) p.1, if P (Fin.last n) then p.2 else -p.2) := by
  ext i
  cases i using Fin.lastCases with
  | last => simp only [flip_apply,ambient_last]
  | cast j => simp only [flip_apply,ambient_castSucc]

theorem flip_mem (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hs : Unconditional R u)
    (P : Fin (n+1) → Prop) {q : E (n+1)} (hq : q ∈ reflected (solid R u)) :
    flip P q ∈ reflected (solid R u) := by
  classical
  obtain ⟨p,rfl⟩ := (ambient n).surjective q
  rw [flip_ambient,mem_reflected hn hR hu]
  intro x hx
  let Q := fun i : Fin n => P i.castSucc
  have hx' : flip Q x ∈ disk n R := mem_disk.mpr
    ((norm_eq (flip_abs Q x)).trans_le (mem_disk.mp hx))
  have h := (mem_reflected hn hR hu).mp hq _ hx'
  rw [← flip_inner,hs _ hx' _ hx (flip_abs Q x)] at h
  change ⟪flip Q p.1,x⟫ + |if P (Fin.last n) then p.2 else -p.2| ≤ _
  split <;> simpa using h

theorem reflected_unconditional (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hs : Unconditional R u) : CapillaryBS.Unconditional (reflected (solid R u)) := by
  classical
  let K := reflected (solid R u)
  have hl (q r : E (n+1)) (h : ∀ i, |q i| = |r i|) :
      K.innerSupportFun q ≤ K.innerSupportFun r := by
    let P := fun i => q i = r i
    have he : flip P r = q := by
      ext i
      rw [flip_apply]
      split
      · exact Eq.symm ‹q i = r i›
      · exact Eq.symm ((abs_eq_abs.mp (h i)).resolve_left ‹¬q i = r i›)
    obtain ⟨p,hp,hp'⟩ := K.exists_mem_inner_eq_innerSupportFun q
    rw [← hp',← he,← flip_inner]
    exact ConvexBody.inner_le_innerSupportFun r (flip_mem hn hR hu hs P hp)
  exact fun q r h => le_antisymm (hl q r h) (hl r q (fun i => (h i).symm))

theorem reflected_interior (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hp : Positive R u) :
    (0 : E (n+1)) ∈ interior (reflected (solid R u) : Set (E (n+1))) := by
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMinOn ⟨_,zero_mem_disk n hR.le⟩ hu.reg.cont
  let S := {p : Space n | ‖p.1‖ * R + |p.2| < u x}
  have ho : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hs : ambient n '' S ⊆ (reflected (solid R u) : Set (E (n+1))) := by
    rintro _ ⟨p,hp,rfl⟩
    refine (mem_reflected hn hR hu).mpr fun y hy => ?_
    have hl := (real_inner_le_norm p.1 y).trans
      (mul_le_mul_of_nonneg_left (mem_disk.mp hy) (norm_nonneg _))
    exact (add_le_add_left hl _).trans ((le_of_lt hp).trans (hm hy))
  apply interior_maximal hs ((ambient n).toHomeomorph.isOpenMap S ho)
  exact ⟨0,by simpa [S] using hp x hx,map_zero _⟩

theorem reflected_upper (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    {q | q ∈ reflected (solid R u) ∧ 0 ≤ z q} = (solid R u : Set (E (n+1))) := by
  ext q
  obtain ⟨p,rfl⟩ := (ambient n).surjective q
  change (ambient n p ∈ reflected (solid R u) ∧ 0 ≤ z (ambient n p)) ↔ ambient n p ∈ solid R u
  rw [mem_reflected hn hR hu,z,ambient_last,mem_solid hn hR hu]
  constructor
  · rintro ⟨hm,hz⟩
    rw [abs_of_nonneg hz] at hm
    exact ⟨hz,hm⟩
  · rintro ⟨hz,hm⟩
    rw [abs_of_nonneg hz]
    exact ⟨hm,hz⟩

end CapillaryBS.Linear
