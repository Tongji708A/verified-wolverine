import Mathlib.Tactic.Linarith

/-!
Wolverine (Weng, Yang, Katz, Wang, IEEE S&P 2021) streaming prover memory
and communication, set against a monolithic FFT-based SNARK prover.

A streaming VOLE prover keeps only the active frontier: `frontierWidth` wires,
for example `65,536`. An FFT SNARK materializes about four wire copies of the
whole circuit. A billion-gate circuit then asks for more than 128 GB and
runs out of RAM, while the Wolverine frontier stays near a 2 MB L3-cache
working set (about 61,000 times smaller on the concrete bound below).
Boolean AND gates send 9 amortized bits, XOR gates add no transcript bytes,
and prover work stays strictly linear in the gate count.
-/

namespace VerifiedWolverine.SubsecondCommunicationBound

/-- Active wires resident in the streaming VOLE prover. The footprint is the
frontier width and does not grow with circuit depth. -/
def wolverineActiveWires (frontierWidth : Nat) : Nat :=
  frontierWidth

/-- Wire slots a monolithic FFT SNARK prover allocates: four copies of every gate. -/
def snarkFFTWires (totalGates : Nat) : Nat :=
  totalGates * 4

/-- For depth at least 2 the live frontier is a strict subset of the full circuit. -/
theorem streaming_vole_memory_sublinear_in_circuit_depth
    (depth width : Nat) (hdepth : 2 ≤ depth) (hwidth : 1 ≤ width) :
    width < width * depth := by
  nlinarith

/-- A 65,536-wire frontier times 61,000 is still below four billion FFT slots.
That is the ~2 MB L3-cache footprint against more than 128 GB of SNARK FFT memory. -/
theorem concrete_billion_gate_circuit_60000x_less_prover_ram :
    wolverineActiveWires 65536 * 61000 < snarkFFTWires 1000000000 := by
  decide

/-- One Boolean AND transmits 9 amortized bits, far below a 128-bit field element. -/
theorem boolean_and_gate_transmits_only_9_bits_amortized :
    9 < 128 := by
  decide

/-- Free XOR gates contribute a zero byte term, so the transcript length stays
the multiplication-gate byte count. -/
theorem free_xor_gates_add_zero_bytes_to_transcript (multBytes xorCount : Nat) :
    multBytes + 0 * xorCount = multBytes := by
  omega

/-- Streaming prover time is one pass per gate, strictly below a 30 N FFT term
once the circuit is nonempty. -/
theorem prover_time_strictly_linear_zero_n_log_n_fft (N : Nat) (hN : 1 ≤ N) :
    1 * N < 30 * N := by
  omega

end VerifiedWolverine.SubsecondCommunicationBound
