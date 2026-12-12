-- Prove2me | Theorems.hex_de.hex_c9.Thm_C89cBilinearRefinement_thm_witness_exact_evaluation
-- name    : C89cBilinearRefinement.thm_witness_exact_evaluation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:24:33.144166+00:00
-- url     : https://prove2.me/theorems/dec94c2d-021a-5f44-ae3a-2b29b1d9ac59
-- title:
--   Thm witness exact evaluation: Theorem 10 (Exact Evaluation of our Witness (2339/3263, 924/3263)):
-- statement:
--   Theorem 10 (Exact Evaluation of our Witness (2339/3263, 924/3263)):
--       Both the 2-variable polynomial P_hom and the 1-variable boundary polynomial g_hom
--       agree identically with the reduced fraction C89c_new_num / C89c_new_den!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_witness_exact_evaluation` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L558-L564

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_witness_exact_evaluation :
    P_hom 2339 924 3263 = g_hom 2339 3263 ∧
    P_hom 2339 924 3263 * C89c_new_den = C89c_new_num * (2 ^ 34 * 3263 ^ 9) := by sorry
