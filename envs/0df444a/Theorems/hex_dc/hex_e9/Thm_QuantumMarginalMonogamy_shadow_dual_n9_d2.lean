-- Prove2me | Theorems.hex_dc.hex_e9.Thm_QuantumMarginalMonogamy_shadow_dual_n9_d2
-- name    : QuantumMarginalMonogamy.shadow_dual_n9_d2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:02:16.453469+00:00
-- url     : https://prove2.me/theorems/dce98e7a-18f8-5155-be7e-a997ff6f465a
-- title:
--   Shadow dual n9 d2: Theorem 4.1(c): Unconditional positive shadow-dual certificate for n = 9, d = 2
-- statement:
--   Theorem 4.1(c): Unconditional positive shadow-dual certificate for n = 9, d = 2
--       proving P_4 >= 1/14 > 1/16 (E_4 <= 104/105, disproving AME(9,2)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.shadow_dual_n9_d2` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L379-L395

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.shadow_dual_n9_d2
    (A1 A2 A3 A4 : Int)
    (hS8 : 0 ≤ 18 - 14 * A1 + 10 * A2 - 6 * A3 + 2 * A4)
    (hW2 : 0 ≤ 36 - 16 * A1 + 4 * A2)
    (hW3 : 0 ≤ -84 + 56 * A1 - 28 * A2 + 8 * A3)
    (hT3 : 0 ≤ 8 * A3 - 84) :
    9 ≤ A4 := by sorry
