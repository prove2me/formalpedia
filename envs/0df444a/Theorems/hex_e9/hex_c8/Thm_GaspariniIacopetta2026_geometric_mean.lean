-- Prove2me | Theorems.hex_e9.hex_c8.Thm_GaspariniIacopetta2026_geometric_mean
-- name    : GaspariniIacopetta2026.geometric_mean
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:07.552578+00:00
-- url     : https://prove2.me/theorems/e9c82df3-3fc8-5f43-85fa-70d529e29609
-- title:
--   The geometric distribution with success probability q has mean 1/q
-- statement:
--   For 0 < q <= 1, sum_{j>=0} (j+1) q (1-q)^j = 1/q.
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Proposition 1, proof

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem geometric_mean (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∑' j : ℕ, ((j : ℝ) + 1) * (q * (1 - q) ^ j) = 1 / q := by
  sorry

end GaspariniIacopetta2026
