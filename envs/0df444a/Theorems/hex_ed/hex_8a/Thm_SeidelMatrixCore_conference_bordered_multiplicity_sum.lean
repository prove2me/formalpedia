-- Prove2me | Theorems.hex_ed.hex_8a.Thm_SeidelMatrixCore_conference_bordered_multiplicity_sum
-- name    : SeidelMatrixCore.conference_bordered_multiplicity_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:45:19.08926+00:00
-- url     : https://prove2.me/theorems/ed8a4a9f-c15a-5803-ae6d-4bed7d37b049
-- title:
--   Conference bordered multiplicity sum (ARR-2026-7X0PMES86C9BRRB1)
-- statement:
--   Formalized theorem `SeidelMatrixCore.conference_bordered_multiplicity_sum` from **Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and Exact O_{Q(sqrt(-15))} Cycle and Wheel Classifications** (`ARR-2026-7X0PMES86C9BRRB1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L44-L46

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.conference_bordered_multiplicity_sum (k : Nat) :
    (4 * k + 1 + 1) / 2 + (4 * k + 1 + 1) / 2 = 4 * k + 2 := by sorry
