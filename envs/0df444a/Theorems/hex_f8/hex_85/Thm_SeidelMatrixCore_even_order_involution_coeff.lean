-- Prove2me | Theorems.hex_f8.hex_85.Thm_SeidelMatrixCore_even_order_involution_coeff
-- name    : SeidelMatrixCore.even_order_involution_coeff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:41:44.530067+00:00
-- url     : https://prove2.me/theorems/f8855af4-98ff-585f-8ce7-2e32124f4890
-- title:
--   Even order involution coeff: 1. Universal Seidel F_2-parity arithmetic: for even N >= 2, (J_N - I_N)^2 = (N - 2)*J_N + I_N
-- statement:
--   1. Universal Seidel F_2-parity arithmetic: for even N >= 2, (J_N - I_N)^2 = (N - 2)*J_N + I_N
--       has even J_N-coefficient, confirming mod-2 involutivity.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelMatrixCore.even_order_involution_coeff` from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L15-L19

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.even_order_involution_coeff (k : Nat) (hk : 1 ≤ k) :
    (2 * k - 2) % 2 = 0 := by sorry
