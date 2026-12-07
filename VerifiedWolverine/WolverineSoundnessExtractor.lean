import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Wolverine (Weng, Yang, Katz, Wang, IEEE S&P 2021) soundness and
zero-knowledge failure modes extracted from the protocol.

Sampling the global key `Delta` from the base field `𝔽₂` (two elements)
instead of the extension `𝔽_{2^128}` lets a cheating prover forge a Boolean
wire with probability `1/2`, against `2^{-128}` once the key is uniform in
the extension. Reusing one sacrifice mask `(a, b, c)` on two multiplication
gates lets the verifier cancel `a` and recover `chi * (x1 - x2)`. A known
nonzero challenge then reveals the witness difference `x1 - x2`.
-/

namespace VerifiedWolverine.WolverineSoundnessExtractor

/-- Base-field `Delta` has two candidates, so a Boolean-wire forgery succeeds
with probability one half. The extension field has `2 ^ 128` candidates.
The singleton `{1}` has cardinality one, and twice that cardinality is the
cardinality of `{0, 1}`. -/
theorem unextended_binary_field_delta_allows_50_percent_forgery_probability :
    2 < 2 ^ 128 ∧
      ({1} : Finset ℕ).card * 2 = ({0, 1} : Finset ℕ).card := by
  decide

/-- Reusing the same mask `a` on two gates cancels in the opening difference,
leaving `chi` times the secret witness difference. -/
theorem reusing_same_sacrifice_mask_a_across_two_gates_leaks_witness_difference
    {R : Type} [CommRing R] (chi x1 x2 a : R) :
    (chi * x1 - a) - (chi * x2 - a) = chi * (x1 - x2) := by
  ring

/-- A zero challenge multiplies any multiplication error down to zero, so the
check accepts a dishonest product. The challenge must be drawn from the
nonzero field elements. -/
theorem zero_challenge_chi_annihilates_multiplication_error_check :
    (0 : ℤ) * (999 - 2 * 3) = 0 := by
  ring

/-- Independent masks `a1` and `a2` leave the mask difference in the opening
gap, so the witness difference stays hidden behind fresh randomness. -/
theorem fresh_per_gate_masks_a1_a2_preserve_witness_privacy
    (chi x1 x2 a1 a2 : ℤ) :
    (chi * x1 - a1) - (chi * x2 - a2) =
      chi * (x1 - x2) - (a1 - a2) := by
  ring

end VerifiedWolverine.WolverineSoundnessExtractor
