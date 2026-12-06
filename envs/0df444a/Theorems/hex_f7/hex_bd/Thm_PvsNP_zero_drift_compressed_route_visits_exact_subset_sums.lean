-- Prove2me | Theorems.hex_f7.hex_bd.Thm_PvsNP_zero_drift_compressed_route_visits_exact_subset_sums
-- name    : PvsNP.zero_drift_compressed_route_visits_exact_subset_sums
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:22:06.695026+00:00
-- url     : https://prove2.me/theorems/f7bd7ec3-72a3-566a-a357-b43ebe2f9f91
-- title:
--   A compressed translation route returns to zero and visits the subset sums
-- statement:
--   Repeat each previous translation excursion with an offset equal to the next weight, resetting after every complete excursion. The final location is always zero. The visited locations are exactly all sums of sublists of the weights.
-- source:
--   Exact native-clock summaries and bounded algebraic response

import Mathlib

set_option autoImplicit false

theorem PvsNP.zero_drift_compressed_route_visits_exact_subset_sums (weights : List ℤ) :
    let moves := weights.foldr (fun w rest => rest ++ [w] ++ rest ++ [-w]) []
    let sums := weights.foldr (fun w (rest : Set ℤ) => rest ∪ {x | x-w ∈ rest}) ({0} : Set ℤ)
    moves.sum = 0 ∧ ({x | x ∈ moves.scanl (· + ·) 0} : Set ℤ) = sums := by sorry
