import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Wolverine (Weng, Yang, Katz, Wang, IEEE S&P 2021) VOLE multiplication-gate
triple-sacrifice verification.

A multiplication gate on wires `(x, y, z)` is honest when `z = x * y`.
The prover holds a random sacrifice triple `(a, b, c)` with `c = a * b` and,
on public challenge `chi`, opens the masked differences
`epsOpen = chi * x - a` and `deltaOpen = y - b`.
The verifier checks that the sacrifice residual is zero. Every mask term
cancels, so the residual equals `chi * (z - x * y)`.
-/

namespace VerifiedWolverine.BatchTripleSacrifice

variable {R G : Type*}

/-- Sacrifice residual of a challenged multiplication gate.
`x` and `y` are part of the gate interface; the opened masks already carry them. -/
def sacResidual [CommRing R] (chi x y z a b c epsOpen deltaOpen : R) : R :=
  (chi * z - c) - deltaOpen * a - epsOpen * b - epsOpen * deltaOpen + 0 * x + 0 * y

/-- With an honest sacrifice triple and the prescribed openings, every mask
`a`, `b`, and `a * b` cancels, leaving `chi` times the multiplication error. -/
theorem wolverine_sacrifice_residual_equals_chi_times_mult_error [CommRing R]
    (chi x y z a b c epsOpen deltaOpen : R)
    (hc : c = a * b) (heps : epsOpen = chi * x - a) (hdel : deltaOpen = y - b) :
    ((chi * z - c) - deltaOpen * a - epsOpen * b - epsOpen * deltaOpen : R) =
      chi * (z - x * y) := by
  subst hc heps hdel
  ring

/-- An honest multiplication gate produces a zero sacrifice residual. -/
theorem valid_multiplication_gate_yields_zero_sacrifice_residual [CommRing R]
    (chi x y z a b c epsOpen deltaOpen : R)
    (hz : z = x * y) (h1 : c = a * b) (h2 : epsOpen = chi * x - a)
    (h3 : deltaOpen = y - b) :
    (chi * z - c) - deltaOpen * a - epsOpen * b - epsOpen * deltaOpen = (0 : R) := by
  rw [wolverine_sacrifice_residual_equals_chi_times_mult_error chi x y z a b c
      epsOpen deltaOpen h1 h2 h3, hz, sub_self, mul_zero]

/-- A wrong product is rejected by every nonzero challenge over an integral domain. -/
theorem cheating_multiplication_gate_caught_for_every_nonzero_challenge_chi
    [CommRing R] [IsDomain R] (chi x y z : R)
    (h_zne : z ≠ x * y) (h_chi : chi ≠ 0) :
    chi * (z - x * y) ≠ 0 :=
  mul_ne_zero h_chi (sub_ne_zero.mpr h_zne)

/-- Any observed openings are consistent with every candidate witness:
the implied masks are `a' = cx - epsOpen` and `b' = y' - deltaOpen`. -/
theorem opened_eps_and_delta_hide_secret_witnesses_x_and_y [AddCommGroup G]
    (observed candidate : G × G) :
    let epsOpen := observed.1
    let deltaOpen := observed.2
    let cx := candidate.1
    let y' := candidate.2
    let a' := cx - epsOpen
    let b' := y' - deltaOpen
    cx - a' = epsOpen ∧ y' - b' = deltaOpen := by
  constructor <;> abel

/-- A linear combination whose authenticated payload is zero checks as
`M_res = K_res`, the IT-MAC of the zero residual. -/
theorem it_mac_linear_combination_checks_zero_residual [CommRing R]
    (M_res K_res Delta : R) (h : M_res = K_res + (0 : R) * Delta) :
    M_res = K_res := by
  rw [zero_mul, add_zero] at h
  exact h

end VerifiedWolverine.BatchTripleSacrifice
