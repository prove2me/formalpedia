-- Prove2me | Theorems.hex_e4.hex_9f.Thm_SeidelMatrixCore_quad15Y_odd
-- name    : SeidelMatrixCore.quad15Y_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:59:24.776787+00:00
-- url     : https://prove2.me/theorems/e49f78c6-444e-5dc2-af48-933f6dff426c
-- title:
--   Quad15 Y odd (ARR-2026-7X0PMES86C9BRRB1)
-- statement:
--   Formalized theorem `SeidelMatrixCore.quad15Y_odd` from **Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and Exact O_{Q(sqrt(-15))} Cycle and Wheel Classifications** (`ARR-2026-7X0PMES86C9BRRB1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L74-L78

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.quad15Y_odd (m : Nat) (hm : 1 ≤ m) :
    quad15Y m % 2 = 1 := by sorry
