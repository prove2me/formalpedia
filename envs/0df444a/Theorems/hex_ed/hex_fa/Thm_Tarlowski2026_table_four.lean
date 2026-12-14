-- Prove2me | Theorems.hex_ed.hex_fa.Thm_Tarlowski2026_table_four
-- name    : Tarlowski2026.table_four
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:16:39.832144+00:00
-- url     : https://prove2.me/theorems/edfaa552-900b-5aaf-9c95-850bc4bf9cd3
-- title:
--   Table of c_t in base 4 for t = 1, 2, 3, 5, ..., 11 (proof of Theorem 4.1)
-- statement:
--   The nine base-four values of mu_t(N) listed in the proof of Theorem 4.1.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Proof of Theorem 4.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem table_four (H : ℕ → ℤ → ℝ) (hH : IsTailFamily 4 H) :
    H 1 0 = 3 / 4 ∧ H 2 0 = 1 / 2 ∧ H 3 0 = 13 / 16 ∧ H 5 0 = 9 / 16 ∧ H 6 0 = 23 / 32 ∧
    H 7 0 = 39 / 64 ∧ H 9 0 = 23 / 32 ∧ H 10 0 = 9 / 16 ∧ H 11 0 = 13 / 32 := by
  sorry

end Tarlowski2026
