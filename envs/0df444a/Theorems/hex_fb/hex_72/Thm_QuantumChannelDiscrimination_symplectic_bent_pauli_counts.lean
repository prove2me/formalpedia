-- Prove2me | Theorems.hex_fb.hex_72.Thm_QuantumChannelDiscrimination_symplectic_bent_pauli_counts
-- name    : QuantumChannelDiscrimination.symplectic_bent_pauli_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:05:10.499569+00:00
-- url     : https://prove2.me/theorems/fb7299b8-c79a-5d21-a3df-fd06d2c03553
-- title:
--   Symplectic bent pauli counts: Exact symplectic-bent Pauli operator count partition for d = 2^n (Theorem 5.1):
-- statement:
--   Exact symplectic-bent Pauli operator count partition for d = 2^n (Theorem 5.1):
--       d*(d + 1)/2 symmetric Paulis + d*(d - 1)/2 antisymmetric Paulis = d^2, with difference d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.symplectic_bent_pauli_counts` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L372-L384

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.symplectic_bent_pauli_counts (d : Nat) :
    d * (d + 1) + d * (d - 1) = 2 * (d * d) ∧
    (1 ≤ d → d * (d + 1) - d * (d - 1) = 2 * d) := by sorry
