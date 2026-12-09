-- Prove2me | Theorems.hex_df.hex_65.Thm_IntegralResistanceCore_balanced_bipartite_chain_1
-- name    : IntegralResistanceCore.balanced_bipartite_chain_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:11:12.554071+00:00
-- url     : https://prove2.me/theorems/df65912e-2c25-5411-a903-8639698ef79c
-- title:
--   Balanced bipartite chain 1: 9. Balanced complete bipartite K_{a,a} divisibility chain:
-- statement:
--   9. Balanced complete bipartite K_{a,a} divisibility chain:
--       2*a | 2*a^2 | 2*a^2*(4*a - 3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntegralResistanceCore.balanced_bipartite_chain_1` from `src/lean/IntegralResistanceMatrixCore.lean` (`ARR-2026-345T4SPZAQ8ECBJF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy", AIRR.SCIENCE record ARR-2026-345T4SPZAQ8ECBJF, https://airr.science/papers/ARR-2026-345T4SPZAQ8ECBJF/ â€” src/lean/IntegralResistanceMatrixCore.lean#L156-L161

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem IntegralResistanceCore.balanced_bipartite_chain_1 (a : Nat) :
    2 * a ∣ 2 * (a * a) := by sorry
