-- Prove2me | Theorems.hex_ed.hex_45.Thm_SeidelMatrixCore_wheel_seidel_det_product
-- name    : SeidelMatrixCore.wheel_seidel_det_product
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:57:53.376351+00:00
-- url     : https://prove2.me/theorems/ed457f55-14ba-528f-a52f-1a34278340d9
-- title:
--   Wheel seidel det product (ARR-2026-7X0PMES86C9BRRB1)
-- statement:
--   Formalized theorem `SeidelMatrixCore.wheel_seidel_det_product` from **Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and Exact O_{Q(sqrt(-15))} Cycle and Wheel Classifications** (`ARR-2026-7X0PMES86C9BRRB1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L172-L177

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.wheel_seidel_det_product (n y c : Nat) :
    Nat.gcd n y * ((c * n * y) / Nat.gcd n y) = c * n * y := by sorry
