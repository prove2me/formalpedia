-- Prove2me | Theorems.hex_e4.hex_c4.Thm_Prove2MeAdjacencyNordhausGaddum_sharp_bound
-- name    : Prove2MeAdjacencyNordhausGaddum.sharp_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:22:54.341317+00:00
-- url     : https://prove2.me/theorems/e4c449ce-de77-502f-8170-53045cd0683f
-- title:
--   Sharp bound with every equality case
-- statement:
--   For every simple graph on n ≥ 2 vertices, the sum of the second-largest adjacency eigenvalues of the graph and its complement is at most −1 + √(n²/2 − n + 1). Equality holds exactly for the blowup of the four-vertex path with four equal parts, clique endpoints and independent inner parts. [Original source](https://pefmath.etf.bg.ac.rs/vol11num1/AADM-Vol11-No1-123-135.pdf#page=11) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/abreu-brondani-adjacency-nordhaus-gaddum/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/abreu-brondani-adjacency-nordhaus-gaddum/REVIEW.md)
-- source:
--   Abreu, Brondani, de Lima and Oliveira, Conjecture 17 and Proposition 16, https://pefmath.etf.bg.ac.rs/vol11num1/AADM-Vol11-No1-123-135.pdf#page=11

import Definitions.hex_0b.hex_4c.Def_Prove2MeAdjacencyNordhausGaddum

open Prove2MeAdjacencyNordhausGaddum

open scoped BigOperators

theorem Prove2MeAdjacencyNordhausGaddum.sharp_bound (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    secondLargest hn G + secondLargest hn Gᶜ ≤ target n ∧
    (secondLargest hn G + secondLargest hn Gᶜ = target n ↔ BalancedPathBlowup G) := by sorry
