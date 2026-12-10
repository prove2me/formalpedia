-- Prove2me | Theorems.hex_f0.hex_ac.Thm_LatinSquareMOLSSNFCore_t02_row_sum_congruence
-- name    : LatinSquareMOLSSNFCore.t02_row_sum_congruence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:08:22.673496+00:00
-- url     : https://prove2.me/theorems/f0ac656b-afc1-5b7d-93b3-41c33a42184d
-- title:
--   T02 row sum congruence (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t02_row_sum_congruence` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L40-L42

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t02_row_sum_congruence (n : Nat) (hn : 3 ≤ n) :
    1 + 1 + 2 * (n - 2) = 2 * (n - 1) := by sorry
