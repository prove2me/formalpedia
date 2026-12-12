-- Prove2me | Theorems.hex_fc.hex_86.Thm_BraidLogConcavityCore_partial_sum_lc_left
-- name    : BraidLogConcavityCore.partial_sum_lc_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:03:43.667781+00:00
-- url     : https://prove2.me/theorems/fc8650f2-c002-5e98-8aa5-dff4e5743d5a
-- title:
--   Partial sum lc left: Left-side (rising) partial-sum log-concavity step:
-- statement:
--   Left-side (rising) partial-sum log-concavity step:
--       if `g_k * g_{j+1} >= g_{k+1} * g_j` for all `0 <= j < k` and `g_k >= 0, g_0 >= 0`,
--       then `S_k^2 >= S_{k-1} * S_{k+1}` where `S_k = sumRange g (k + 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BraidLogConcavityCore.partial_sum_lc_left` from `src/lean/BraidLogConcavityCore.lean` (`ARR-2026-5ZPFJFNXYV9PVBDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions", AIRR.SCIENCE record ARR-2026-5ZPFJFNXYV9PVBDN, https://airr.science/papers/ARR-2026-5ZPFJFNXYV9PVBDN/ (DOI: 10.5281/zenodo.24647841) — src/lean/BraidLogConcavityCore.lean#L295-L330

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem BraidLogConcavityCore.partial_sum_lc_left (g : Nat → Int) (k : Nat)
    (hg0 : 0 ≤ g 0) (hgk : 0 ≤ g k)
    (hlc : ∀ j, j < k → g (k + 1) * g j ≤ g k * g (j + 1)) :
    sumRange g k * (sumRange g (k + 1) + g (k + 1)) ≤ (sumRange g (k + 1)) ^ 2 := by sorry
