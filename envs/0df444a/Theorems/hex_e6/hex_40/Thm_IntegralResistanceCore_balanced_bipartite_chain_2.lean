-- Prove2me | Theorems.hex_e6.hex_40.Thm_IntegralResistanceCore_balanced_bipartite_chain_2
-- name    : IntegralResistanceCore.balanced_bipartite_chain_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:11:23.522001+00:00
-- url     : https://prove2.me/theorems/e640e33a-0b75-5c1a-9542-4687c0075057
-- title:
--   Balanced bipartite chain 2 (ARR-2026-345T4SPZAQ8ECBJF)
-- statement:
--   Formalized theorem `IntegralResistanceCore.balanced_bipartite_chain_2` from **Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy, and Block-Cut Resistance Invariance** (`ARR-2026-345T4SPZAQ8ECBJF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IntegralResistanceMatrixCore.lean` (`ARR-2026-345T4SPZAQ8ECBJF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy", AIRR.SCIENCE record ARR-2026-345T4SPZAQ8ECBJF, https://airr.science/papers/ARR-2026-345T4SPZAQ8ECBJF/ â€” src/lean/IntegralResistanceMatrixCore.lean#L163-L165

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem IntegralResistanceCore.balanced_bipartite_chain_2 (a : Nat) :
    2 * (a * a) ∣ 2 * (a * a) * (4 * a - 3) := by sorry
