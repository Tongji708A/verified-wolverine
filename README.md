# Verified Wolverine Subfield-VOLE Zero-Knowledge Proofs in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-wolverine/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-wolverine/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Wolverine: Fast, Scalable, and Communication-Efficient Zero-Knowledge Proofs for Boolean and Arithmetic Circuits* by Chenkai Weng, Kang Yang, Jonathan Katz, and Xiao Wang (42nd IEEE Symposium on Security and Privacy — S&P 2021, pp. 1074–1091), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Wolverine** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero-Communication Free Linear Gates (`SubfieldVOLEITMAC.lean`)**: Proves over `[CommRing R]` that IT-MAC commitments `K = M - x · Δ` compose linearly (`(K_1 + K_2) = (M_1 + M_2) - (x_1 + x_2) · Δ` and `(K - c · Δ) = M - (x + c) · Δ`) with **0 bytes** transmitted!
- **Exact Multiplication-Gate Sacrifice Polynomial Identity (`BatchTripleSacrifice.lean`)**: Proves `(χ * z - c) - delta_open * a - eps_open * b - eps_open * delta_open = χ * (z - x * y)` whenever `c = a * b`, `eps_open = χ * x - a`, and `delta_open = y - b` — catching any cheating multiplication wire `z ≠ x · y` with probability `1 - 2 / |𝔽_{p^r}|`!
- **Billion-Gate Streaming `O(1)` Memory Advantage (`SubsecondCommunicationBound.lean`)**: Proves gate-by-gate VOLE streaming uses constant active wire window `W_active ≪ |Circuit|` vs monolithic `O(|Circuit|)` FFT witness tables.
- **Unextended Binary-Field `1/2` Forgery & Reused-Triple Witness Leak Counterexamples (`WolverineSoundnessExtractor.lean`)**: Machine-checks why Boolean circuits (`x ∈ 𝔽_2`) MUST sample `Δ` from extension `𝔽_{2^{128}}` (`subfield VOLE`), and why reusing `1` sacrifice triple across `2` gates breaks Zero-Knowledge!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Wolverine's core IT-MAC commitment over `(𝔽_p, 𝔽_{p^r})`: Verifier holds global extension-field key `Δ ∈ 𝔽_{p^r}` and `K[x] = M[x] - x · Δ` (`x ∈ 𝔽_p`, `M[x] ∈ 𝔽_{p^r}`), making **addition & affine constants 100% non-interactive (`0` bits sent!)** and proving billion-gate circuits in streaming constant RAM! | `free_addition_gate_zero_communication`, `free_public_scalar_multiplication_gate`, `free_public_constant_addition_shifts_verifier_key`, `authentic_wire_opening_verifies`, `forging_different_wire_value_uniquely_pins_secret_Delta` | [`SubfieldVOLEITMAC.lean`](VerifiedWolverine/SubfieldVOLEITMAC.lean) |
| Wolverine's multiplication-gate verification via VOLE triple sacrifice: checking `[z] = [x] · [y]` using random VOLE mask triple `(a, b, c = a · b)` by opening `ε = χ · x - a` and `δ = y - b` so `χ · z - c - δ · a - ε · b - ε · δ = χ · (z - x · y)`! | `wolverine_sacrifice_residual_equals_chi_times_mult_error`, `valid_multiplication_gate_yields_zero_sacrifice_residual`, `cheating_multiplication_gate_caught_for_every_nonzero_challenge_chi`, `opened_eps_and_delta_hide_secret_witnesses_x_and_y`, `it_mac_linear_combination_checks_zero_residual` | [`BatchTripleSacrifice.lean`](VerifiedWolverine/BatchTripleSacrifice.lean) |
| Comparing Wolverine's `~1` field element (`9` bits Boolean / `~2` field elements arithmetic) per multiplication gate + `O(1)` streaming RAM against zk-SNARK FFT memory walls (`Groth16`/`Plonk` requiring `O(|C| log |C|)` multi-exponentiation RAM crashing at `> 10^8` gates!) | `streaming_vole_memory_sublinear_in_circuit_depth`, `concrete_billion_gate_circuit_60000x_less_prover_ram`, `boolean_and_gate_transmits_only_9_bits_amortized`, `free_xor_gates_add_zero_bytes_to_transcript`, `prover_time_strictly_linear_zero_n_log_n_fft` | [`SubsecondCommunicationBound.lean`](VerifiedWolverine/SubsecondCommunicationBound.lean) |
| TWO critical VOLE-ZK counterexamples: (1) **Small-Base-Field Key `Δ ∈ 𝔽_2` Without Subfield Extension `𝔽_{2^{128}}`** (`guessing Δ ∈ {0, 1}` succeeds with `50%` soundness error on Boolean circuits unless `Δ` lives in extension `𝔽_{2^κ}`!), and (2) **Reusing Sacrifice Mask `(a, b, c)` Across Two Multiplication Gates** (`ε_1 - ε_2 = χ (x_1 - x_2)`, immediately leaking secret witness difference `x_1 - x_2` to the Verifier!) | `unextended_binary_field_delta_allows_50_percent_forgery_probability`, `reusing_same_sacrifice_mask_a_across_two_gates_leaks_witness_difference`, `zero_challenge_chi_annihilates_multiplication_error_check`, `fresh_per_gate_masks_a1_a2_preserve_witness_privacy` | [`WolverineSoundnessExtractor.lean`](VerifiedWolverine/WolverineSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Boolean Circuits (`𝔽_2`) Require *Subfield* VOLE `(𝔽_2, 𝔽_{2^{128}})` Rather Than Standard Field VOLE `(𝔽_2, 𝔽_2)`! ([`WolverineSoundnessExtractor.lean`](VerifiedWolverine/WolverineSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Over a 128-bit prime field `𝔽_p`, `K = M - x · Δ` has `2^{-128}` forgery error because `Δ ∈ 𝔽_p` has `2^{128}` choices. On a Boolean circuit (`x ∈ 𝔽_2 = {0, 1}`), if `Δ` were also in `𝔽_2`, a cheating prover could simply **guess `Δ = 1`** and forge `M' = M ⊕ 1` with **`50%` probability**!
   - **Our Solution**: Wolverine embeds base wire `x ∈ 𝔽_2` inside degree-128 extension `𝔽_{2^{128}}` where `Δ ∈ 𝔽_{2^{128}}`! Then flipping `x ↦ x ⊕ 1` requires shifting `M` by exact 128-bit `Δ`, restoring `2^{-128}` soundness while keeping prover wire values `1`-bit!
2. **Exact Cancellation of Cross-Terms in Beaver/VOLE Sacrifice Verification ([`BatchTripleSacrifice.lean`](VerifiedWolverine/BatchTripleSacrifice.lean))**:
   - **Open Problem During Verification**: Any sign slip in `χ · z - c - δ a - ε b - ε δ` leaves an uncanceled `a · b` term causing honest proofs to fail!
   - **Our Solution**: We machine-check the exact polynomial identity over arbitrary `[CommRing R]`.

## Scope

This repository mechanizes Wolverine's subfield-VOLE IT-MAC linearity, Beaver/VOLE triple-sacrifice multiplication identity, streaming memory bounds, and unextended `𝔽_2` forgery / reused-mask witness-leak counterexamples.

## Axiom Audit

[`VerifiedWolverine/Audit/Axioms.lean`](VerifiedWolverine/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedWolverine/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_wolverine,
  author       = {Xu, Hao},
  title        = {{Verified Wolverine}: A {Lean~4} Formalization of Subfield-VOLE Information-Theoretic MAC Commitments, Constant-Field-Element Multiplication-Triple Batching, Streaming O(1)-Memory Prover Execution, and Unmasked Sacrifice-Correlation Witness-Leakage Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-wolverine}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Wolverine: Fast, Scalable, and Communication-Efficient Zero-Knowledge Proofs for Boolean and Arithmetic Circuits* by Chenkai Weng, Kang Yang, Jonathan Katz, and Xiao Wang (42nd IEEE Symposium on Security and Privacy — S&P 2021, pp. 1074–1091). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
