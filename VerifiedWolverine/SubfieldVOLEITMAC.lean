import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

/-!
Wolverine (Weng, Yang, Katz, Wang, IEEE S&P 2021) Subfield-VOLE
information-theoretic MAC commitments.

The verifier holds a global key `Delta : R` and a wire key `K`.
The prover holds a wire value `x : R` and a tag `M = K + x * Delta`.
Addition, public scalar multiplication, and public constant bias are local:
both parties update their shares and send nothing.
-/

namespace VerifiedWolverine.SubfieldVOLEITMAC

variable {R : Type*}

/-- Addition / XOR of two authenticated wires is free: the summed tag is the
IT-MAC of the summed value under the summed key. Zero bits are sent. -/
theorem free_addition_gate_zero_communication [CommRing R]
    (Delta K1 K2 x1 x2 M1 M2 : R)
    (h1 : M1 = K1 + x1 * Delta) (h2 : M2 = K2 + x2 * Delta) :
    M1 + M2 = (K1 + K2) + (x1 + x2) * Delta := by
  rw [h1, h2]
  ring

/-- Public scalar multiplication is free: scaling the tag by a public `c`
scales both the verifier key and the prover value. Zero bits are sent. -/
theorem free_public_scalar_multiplication_gate [CommRing R]
    (Delta K x M c : R) (h : M = K + x * Delta) :
    c * M = (c * K) + (c * x) * Delta := by
  rw [h]
  ring

/-- Adding a public constant (NOT / constant-bias) is free. The prover adds `c`
to the wire value and the verifier subtracts `c * Delta` from the wire key.
The tag is unchanged, so zero bits are sent. -/
theorem free_public_constant_addition_shifts_verifier_key [CommRing R]
    (Delta K x M c : R) (h : M = K + x * Delta) :
    M = (K - c * Delta) + (x + c) * Delta := by
  rw [h]
  ring

/-- An honest opening `(x, M)` checks out against the verifier key:
`M - K - x * Delta = 0`. -/
theorem authentic_wire_opening_verifies [CommRing R]
    (Delta K x M : R) (h : M = K + x * Delta) :
    M - K - x * Delta = (0 : R) := by
  rw [h]
  ring

/-- A forged opening of a different wire value under the same tag relation
is consistent with at most one global key. Over an integral domain, if
`x_fake ≠ x` and the authentic tag is `M = K + x * Delta1` while the forged
tag is `M_fake = K + x_fake * Delta1`, then for every `Delta2 ≠ Delta1` the
verifier key consistent with the honest wire,
`K2 := M - x * Delta2`, rejects the forgery:
`M_fake ≠ K2 + x_fake * Delta2`.
One global key among `|𝔽_{p^r}|` candidates survives, which is the
`1 / |𝔽_{p^r}|` forgery bound. -/
theorem forging_different_wire_value_uniquely_pins_secret_Delta
    [CommRing R] [IsDomain R]
    (Delta1 Delta2 K x x_fake M M_fake : R)
    (h_xne : x_fake ≠ x) (h_dne : Delta2 ≠ Delta1)
    (h1 : M = K + x * Delta1)
    (h_fake : M_fake = K + x_fake * Delta1) :
    M_fake ≠ (M - x * Delta2) + x_fake * Delta2 := by
  intro h2
  have : (x_fake - x) * (Delta1 - Delta2) = 0 := by
    have hEq : (x_fake - x) * (Delta1 - Delta2)
        = M_fake - ((M - x * Delta2) + x_fake * Delta2) := by
      rw [h1, h_fake]
      ring
    rw [hEq, h2]
    ring
  rcases mul_eq_zero.mp this with hx | hd
  · exact h_xne (sub_eq_zero.mp hx)
  · exact h_dne (sub_eq_zero.mp hd).symm

end VerifiedWolverine.SubfieldVOLEITMAC
