-- Prove2me | Theorems.hex_fd.hex_d5.Thm_C89cBilinearRefinement_thm_eulerian_parity_annihilation_K6
-- name    : C89cBilinearRefinement.thm_eulerian_parity_annihilation_K6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:26:27.630147+00:00
-- url     : https://prove2.me/theorems/fdd5cc74-6053-5a25-894d-a0ebd12db523
-- title:
--   Thm eulerian parity annihilation K6: Corollary 5b: Specialization to K_6 (t = 6): sum over all 64 vertex-split bit assignments
-- statement:
--   Corollary 5b: Specialization to K_6 (t = 6): sum over all 64 vertex-split bit assignments
--       equals 64 iff all 6 vertices have even degree, else 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_eulerian_parity_annihilation_K6` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L431-L436

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_eulerian_parity_annihilation_K6 (d0 d1 d2 d3 d4 d5 : Bool) :
    eulerianSum [d0, d1, d2, d3, d4, d5] =
      if allEven [d0, d1, d2, d3, d4, d5] then 64 else 0 := by sorry
