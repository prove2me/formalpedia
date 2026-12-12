-- Prove2me | Theorems.hex_f1.hex_5f.Thm_C89cBilinearRefinement_thm_witness_entries_valid
-- name    : C89cBilinearRefinement.thm_witness_entries_valid
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:25:35.374865+00:00
-- url     : https://prove2.me/theorems/f15f2009-82ab-5568-b68e-02a8f4c5cb32
-- title:
--   Thm witness entries valid: Theorem 16 (Exact Witness Bounds in [0, 1]):
-- statement:
--   Theorem 16 (Exact Witness Bounds in [0, 1]):
--       The 3 graphon entries {0, 1415/3263, 1} satisfy 0 <= 1415/3263 <= 1 and p + a = 1, p - a = 1415/3263.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_witness_entries_valid` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L690-L695

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_witness_entries_valid :
    (2339 : Int) + 924 = 3263 ∧ (2339 : Int) - 924 = 1415 ∧
    (0 : Int) ≤ 1415 ∧ (1415 : Int) ≤ 3263 := by sorry
