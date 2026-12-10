-- Prove2me | Theorems.hex_de.hex_6e.Thm_LatinSquareMOLSSNFCore_t13_bezout_squares_coprime
-- name    : LatinSquareMOLSSNFCore.t13_bezout_squares_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:09:51.468591+00:00
-- url     : https://prove2.me/theorems/de6e405e-0e2f-51af-b339-6bfb348463bc
-- title:
--   T13 bezout squares coprime (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t13_bezout_squares_coprime` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L106-L123

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t13_bezout_squares_coprime (n : Nat) (hn : 1 ≤ n) :
    (4 * (n * n)) - (2 * n - 1) * (2 * n + 1) = 1 := by sorry
