import Mathlib

/-! # The cap and the reflected model body

The ambient dimension is n+1 and c denotes the cosine of the contact angle.
The last coordinate is vertical. We use the ordinary unit normal to parametrize
the translated cap, as on pp. 2–3.
-/
noncomputable section
namespace CapillaryBS

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {n : ℕ}

def z (x : E (n+1)) := x (Fin.last n)
def axial (n : ℕ) : E (n+1) := EuclideanSpace.single (Fin.last n) (1:ℝ)
def pos (d : ℕ) : Set (E d) := {x | ∀ i, 0 < x i}
def sector (c : ℝ) : Set (E (n+1)) := {y | y ∈ pos (n+1) ∧ c*‖y‖ < z y}

def root (c : ℝ) (x : E (n+1)) := Real.sqrt ((1-c^2)*‖x‖^2 + c^2*(z x)^2)
def gaugeC (c : ℝ) (x : E (n+1)) := (c*|z x| + root c x)/(1-c^2)
def V (c : ℝ) (x : E (n+1)) := gaugeC c x ^ 2 / 2
def DV (c : ℝ) (x : E (n+1)) := (gaugeC c x / root c x) • (x + (c * gaugeC c x) • axial n)
def jac (c : ℝ) (y : E (n+1)) := (1-c*z y/‖y‖) ^ (n+2)

end CapillaryBS
