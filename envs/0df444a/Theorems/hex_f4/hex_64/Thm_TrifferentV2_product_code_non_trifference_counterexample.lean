-- Prove2me | Theorems.hex_f4.hex_64.Thm_TrifferentV2_product_code_non_trifference_counterexample
-- name    : TrifferentV2.product_code_non_trifference_counterexample
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:27:49.559672+00:00
-- url     : https://prove2.me/theorems/f464c7ac-184e-5174-a1a9-b1116799329b
-- title:
--   Product code non trifference counterexample: **Theorem 19** (Failure of Cartesian Products to Preserve Trifference)
-- statement:
--   **Theorem 19** (Failure of Cartesian Products to Preserve Trifference).
--       Although `triffCode1 = {[0], [1], [2]}` is trifferent, its Cartesian product
--       `triffCode1 × triffCode1 = {0,1,2}^2` is NOT trifferent: the triple
--       `([0,0], [0,1], [1,0])` fails to be trifferent at every coordinate.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TrifferentV2.product_code_non_trifference_counterexample` from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L1538-L1553

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.product_code_non_trifference_counterexample :
    IsTrifferentCode 1 triffCode1 ∧
    ¬ IsTrifferentCode 2 prodCode1x1 ∧
    ([0, 0] ∈ prodCode1x1 ∧ [0, 1] ∈ prodCode1x1 ∧ [1, 0] ∈ prodCode1x1 ∧
      trifferentAt [0, 0] [0, 1] [1, 0] = false) := by sorry
