-- Prove2me | Theorems.hex_f4.hex_dd.Thm_SLkWildCore_middle_row_rank_drop_k3
-- name    : SLkWildCore.middle_row_rank_drop_k3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:18:27.97456+00:00
-- url     : https://prove2.me/theorems/f4dd2e08-831a-5600-9043-bd05b1db4d1f
-- title:
--   Middle row rank drop k3: Exact k = 3 middle-row rank-drop obstruction over Z:
-- statement:
--   Exact k = 3 middle-row rank-drop obstruction over Z:
--       if all four 2x2 contiguous minors of a 3x3 integer matrix vanish, its 3x3 determinant is 0 (never 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SLkWildCore.middle_row_rank_drop_k3` from `src/lean/SLkWildCore.lean` (`ARR-2026-2CENJW9FJX869AMT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions, and the Rank-3 Phase", AIRR.SCIENCE record ARR-2026-2CENJW9FJX869AMT, https://airr.science/papers/ARR-2026-2CENJW9FJX869AMT/ (DOI: 10.5281/zenodo.24641738) — src/lean/SLkWildCore.lean#L141-L171

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem SLkWildCore.middle_row_rank_drop_k3 (a b c d e f g h i : Int)
    (hNW : det2 a b d e = 0) (hNE : det2 b c e f = 0)
    (hSW : det2 d e g h = 0) (hSE : det2 e f h i = 0) :
    det3 a b c d e f g h i = 0 := by sorry
