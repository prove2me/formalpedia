-- Prove2me | Theorems.hex_e2.hex_f4.Thm_CollectiveTreeExploration_Async_LB_BCR_hard_one
-- name    : CollectiveTreeExploration.Async.LB.BCR.hard_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:35:45.276591+00:00
-- url     : https://prove2.me/theorems/e2f43c56-0a6b-5c11-bf6a-d5019d4090d6
-- title:
--   Base case: a path is a hard width-1 traversal instance
-- statement:
--   Let $G_1(s)$ be the instance that grows a path of length $s$ below the root, one unary fork at a time. Then $\mathrm{Hard}(1,1,1,G_1)$ holds. For every scale $s\ge1$, every realization is a well-formed width-1 instance ending at a single leaf of depth $s$. Moreover, every sub-feasible fractional map $y$ with initial inner mass $\tau_y(\emptyset)$ satisfies
--   $$\mathbb E\Big[\sum_t \mathrm{OT}\big(y(h_t),y(h_{t+1})\big)+s\,\big|\tau_y(h_{t+1})-\tau_y(h_t)\big|\Big]\ \ge\ s\,\tau_y(\emptyset).$$
--
--   This is the base of the BCR23 induction: on a path, the mass that stays inside the instance has to move down one edge per update.
--
--   **Formalization Note** The objects (random instances $\mathrm{Adv}$, expected cost $E$, escape-price cost $\mathrm{scost}$, sub-feasibility, $\mathrm{Hard}$, `gen1`, `genSucc`, `Gf`, `mOf`, `eOf`, `Dnext`, `Cnext`, $\gamma$) are defined in `Def_CollectiveTreeExploration_Async_LB_BCR`; instances, layers, transport costs and depths are those of `Def_CollectiveTreeExploration_Async_LB_Traversal`.
-- source:
--   Bubeck–Coester–Rabani, 'The Randomized k-Server Conjecture Is False!' (STOC 2023, arXiv:2211.05753), §3.3 (base case $\mathcal M_0$ of the inductive construction, p. 8).

import Mathlib
import Definitions.hex_08.hex_c1.Def_CollectiveTreeExploration_Async_LB_BCR

namespace CollectiveTreeExploration.Async.LB.BCR

open scoped BigOperators

/-- S1: the chain family is hard for width 1 with ratio 1. -/
theorem hard_one : Hard 1 1 1 gen1 := by sorry

end CollectiveTreeExploration.Async.LB.BCR
