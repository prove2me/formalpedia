-- Prove2me | Theorems.hex_ea.hex_8d.Thm_QuantumMarginalMonogamy_piecewise_P1_P2_purity_envelope_crossover
-- name    : QuantumMarginalMonogamy.piecewise_P1_P2_purity_envelope_crossover
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:02:57.68958+00:00
-- url     : https://prove2.me/theorems/ea8d9b66-88a4-5d51-bf7c-9509aec63ff9
-- title:
--   Piecewise P1 P2 purity envelope crossover: Theorem 5.1(c): Exact piecewise universal (P_1, P_2) purity envelope with sharp crossover
-- statement:
--   Theorem 5.1(c): Exact piecewise universal (P_1, P_2) purity envelope with sharp crossover
--       at P_1* = (d + 1) / (2 * d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.piecewise_P1_P2_purity_envelope_crossover` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L514-L538

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.piecewise_P1_P2_purity_envelope_crossover
    (d s P1 P2 : Int) (hd : 2 ≤ d)
    (hW2 : 0 ≤ s - 2 * d * P1 + d ^ 2 * P2)
    (hTsallis : 0 ≤ s - 2 * P1 + P2) :
    2 * d * P1 - s ≤ d ^ 2 * P2 ∧
    2 * P1 - s ≤ P2 ∧
    d ^ 2 * (2 * P1 - s) - (2 * d * P1 - s) = (d - 1) * (2 * d * P1 - (d + 1) * s) ∧
    (d ^ 2 * (2 * P1 - s) ≥ 2 * d * P1 - s ↔ 2 * d * P1 ≥ (d + 1) * s) := by sorry
