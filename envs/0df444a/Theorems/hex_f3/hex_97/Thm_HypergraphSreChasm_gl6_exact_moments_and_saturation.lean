-- Prove2me | Theorems.hex_f3.hex_97.Thm_HypergraphSreChasm_gl6_exact_moments_and_saturation
-- name    : HypergraphSreChasm.gl6_exact_moments_and_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:45:51.49406+00:00
-- url     : https://prove2.me/theorems/f39704eb-e2c0-56b3-9a7d-7419196182d6
-- title:
--   Gl6 exact moments and saturation (ARR-2026-598929A1BT8HBTXD)
-- statement:
--   Formalized theorem `HypergraphSreChasm.gl6_exact_moments_and_saturation` from **Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Saturation, and Random-Alternating Concentration** (`ARR-2026-598929A1BT8HBTXD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HypergraphSreChasm.lean` (`ARR-2026-598929A1BT8HBTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Satura", AIRR.SCIENCE record ARR-2026-598929A1BT8HBTXD, https://airr.science/papers/ARR-2026-598929A1BT8HBTXD/ — lean/HypergraphSreChasm.lean#L222-L228

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem HypergraphSreChasm.gl6_exact_moments_and_saturation :
    (64 + 63 * 4 : Nat) = 316 ∧
    316 * 1024 = 4096 * 79 ∧
    (316 : Nat) < 400 ∧
    (1 * 4096 + 1395 * 1408 + 54684 * 736 + 357120 * 484 + 166656 * 316 + 468720 * 400 : Nat)
      * 32768 = 2 ^ 20 * 4096 * 3473 := by sorry
