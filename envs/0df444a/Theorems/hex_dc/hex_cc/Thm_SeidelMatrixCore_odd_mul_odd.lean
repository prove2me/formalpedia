-- Prove2me | Theorems.hex_dc.hex_cc.Thm_SeidelMatrixCore_odd_mul_odd
-- name    : SeidelMatrixCore.odd_mul_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:42:14.588033+00:00
-- url     : https://prove2.me/theorems/dccccfdc-04d0-5b5a-94fd-e0e804c7f6e0
-- title:
--   Odd mul odd: 2. Odd product preservation: if every invariant factor is odd, their product is odd
-- statement:
--   2. Odd product preservation: if every invariant factor is odd, their product is odd.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelMatrixCore.odd_mul_odd` from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L21-L24

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.odd_mul_odd (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by sorry
