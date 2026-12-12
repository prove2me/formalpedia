-- Prove2me | Theorems.hex_fc.hex_3b.Thm_MatroidHStarCore_ch_term_exponent_excess
-- name    : MatroidHStarCore.ch_term_exponent_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:31:41.5703+00:00
-- url     : https://prove2.me/theorems/fc3be975-0083-5e7e-b525-2a28fd999b29
-- title:
--   Ch term exponent excess: Exact exponent excess for every circuit-hyperplane term (`k >= 2, j >= 0`):
-- statement:
--   Exact exponent excess for every circuit-hyperplane term (`k >= 2, j >= 0`):
--       `k * (j + 1) = ((k - 1) + j) + (k - 1) * j + 1 > (k - 1) + j`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.ch_term_exponent_excess` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L715-L725

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.ch_term_exponent_excess (k j : Nat) (hk : 2 ≤ k) :
    k * (j + 1) = (k - 1 + j) + (k - 1) * j + 1 ∧ (k - 1 + j) < k * (j + 1) := by sorry
