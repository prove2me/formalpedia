-- Prove2me | Theorems.hex_f3.hex_7a.Thm_Prove2MePlanarSubtraction_exact_slice
-- name    : Prove2MePlanarSubtraction.exact_slice
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:52:36.601294+00:00
-- url     : https://prove2.me/theorems/f37ace71-cd1e-599d-8110-f37bfae217a9
-- title:
--   Binomial parity at every point of the main residue
-- statement:
--   For all natural n and y, the player to move wins from (69n+55,y) exactly when the binomial coefficient n choose y+1 is odd. [Original source](https://arxiv.org/html/2307.12458v4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/planar-subtraction-games/PROOF.md)
-- source:
--   Larsson, Saha and Yokoo, Definition 56 and Conjecture 57, and Gurvich and Vyalyi, Conjecture 2, https://arxiv.org/html/2307.12458v4

import Definitions.hex_16.hex_bd.Def_Prove2MePlanarSubtraction

open Prove2MePlanarSubtraction

open scoped BigOperators

theorem Prove2MePlanarSubtraction.exact_slice (n y : ℕ) : Wins (69*n+55) y ↔ Odd (n.choose (y+1)) := by sorry
