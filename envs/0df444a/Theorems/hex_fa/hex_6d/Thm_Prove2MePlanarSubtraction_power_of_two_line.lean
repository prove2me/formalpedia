-- Prove2me | Theorems.hex_fa.hex_6d.Thm_Prove2MePlanarSubtraction_power_of_two_line
-- name    : Prove2MePlanarSubtraction.power_of_two_line
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:52:47.608477+00:00
-- url     : https://prove2.me/theorems/fa6dc651-9bcf-5fdd-868c-82b8298722fe
-- title:
--   The precise exceptional line
-- statement:
--   For every natural height y, the player to move at (138y+124,y) wins exactly when y+1 is a power of two. [Original source](https://arxiv.org/html/2307.12458v4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/planar-subtraction-games/PROOF.md)
-- source:
--   Larsson, Saha and Yokoo, Definition 56 and Conjecture 57, and Gurvich and Vyalyi, Conjecture 2, https://arxiv.org/html/2307.12458v4

import Definitions.hex_16.hex_bd.Def_Prove2MePlanarSubtraction

open Prove2MePlanarSubtraction

open scoped BigOperators

theorem Prove2MePlanarSubtraction.power_of_two_line (y : ℕ) : Wins (138*y+124) y ↔ ∃ k : ℕ, y+1=2^k := by sorry
