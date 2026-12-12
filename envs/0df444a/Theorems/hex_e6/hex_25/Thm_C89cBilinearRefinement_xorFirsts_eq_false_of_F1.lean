-- Prove2me | Theorems.hex_e6.hex_25.Thm_C89cBilinearRefinement_xorFirsts_eq_false_of_F1
-- name    : C89cBilinearRefinement.xorFirsts_eq_false_of_F1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:26:22.074346+00:00
-- url     : https://prove2.me/theorems/e6251c92-390b-5bcd-b6b9-70834f457b3f
-- title:
--   Xor Firsts eq false of F1 (ARR-2026-017CHMFJMS9YM9BG)
-- statement:
--   Formalized theorem `C89cBilinearRefinement.xorFirsts_eq_false_of_F1` from **Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)** (`ARR-2026-017CHMFJMS9YM9BG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L199-L203

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.xorFirsts_eq_false_of_F1 (ps : List (Bool × Bool)) (zm1 : Bool)
    (hF : inF ps true zm1 = true) : xorFirsts ps = false := by sorry
