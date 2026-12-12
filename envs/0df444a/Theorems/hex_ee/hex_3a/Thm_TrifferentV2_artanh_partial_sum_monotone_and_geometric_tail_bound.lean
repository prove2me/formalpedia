-- Prove2me | Theorems.hex_ee.hex_3a.Thm_TrifferentV2_artanh_partial_sum_monotone_and_geometric_tail_bound
-- name    : TrifferentV2.artanh_partial_sum_monotone_and_geometric_tail_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:27:01.747579+00:00
-- url     : https://prove2.me/theorems/ee3a59c0-8f61-53ab-801c-3e3153b54d12
-- title:
--   Artanh partial sum monotone and geometric tail bound: **Theorem 17** (Universal Exact-Integer Artanh / Logarithm Series Geometric Tail Bracket)
-- statement:
--   **Theorem 17** (Universal Exact-Integer Artanh / Logarithm Series Geometric Tail Bracket).
--       For all `0 < u < v`, `q ≥ 1`, and `m ≥ 1`, the exact integer-scaled partial-sum increment
--       `L_{q+m}(u/v) - L_q(u/v)` (where `L_q(χ) = 2 ∑_{k=0}^{q-1} χ^{2k+1} / (2k+1)`) satisfies:
--       (i) strict positivity `artanhTailNum u v q m > 0`, and
--       (ii) the universal cleared-denominator geometric majorant
--            `(2q + 1) (v^2 - u^2) · artanhTailNum u v q m < 2 · oddProd q m · u^{2q+1} · v^{2m}`,
--       equivalent to `0 < L_{q+m}(u/v) - L_q(u/v) < (2/(2q+1)) · (u/v)^{2q+1} / (1 - (u/v)^2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TrifferentV2.artanh_partial_sum_monotone_and_geometric_tail_bound` from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L1437-L1511

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.artanh_partial_sum_monotone_and_geometric_tail_bound
    (u v q m : Nat) (hu : 0 < u) (huv : u < v) (hm : m ≥ 1) :
    0 < artanhTailNum u v q m ∧
    (2 * q + 1) * (v ^ 2 - u ^ 2) * artanhTailNum u v q m <
      2 * oddProd q m * u ^ (2 * q + 1) * v ^ (2 * m) := by sorry
