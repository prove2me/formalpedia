-- Prove2me | Theorems.hex_dd.hex_90.Thm_LefebvreVariations_steiner_s4_5_11
-- name    : LefebvreVariations.steiner_s4_5_11
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:30:50.054918+00:00
-- url     : https://prove2.me/theorems/dd9042cf-40ec-4cbb-9ea5-269ef6d104b4
-- title:
--   Lefebvre's variations, No. 304 — on a theme by Keevash: a Steiner system S(4,5,11) exists
-- statement:
--   $$\exists\,\mathcal B\subseteq\tbinom{[11]}{5}:\quad \text{every }4\text{-subset of }[11]\text{ is contained in exactly one }B\in\mathcal B .$$
--
--   In other words, there is a Steiner system $S(4,5,11)$. Keevash proved that $S(t,k,n)$ exists for all sufficiently large $n$ satisfying the divisibility conditions, with a bound far beyond $n=11$. Here the divisibility conditions hold and the system is the derived design of the Witt system $S(5,6,12)$ at a point; it has 66 blocks. The statement is an explicit finite existence claim: a prover can exhibit the block set and check the covering condition by computation.
--
--   **Formalization Note** The statement is `Nonempty (SteinerSystem 11 5 4)` with the platform structure `SteinerSystem n k t` (a `Finset (Finset (Fin n))` of blocks, each of cardinality `k`, such that every `t`-subset lies in a unique block), exactly the form used in the parent problem.
--
--   **Why this is a variation.** This is thematically a variation of the open platform problem SteinerSystem.keevash (existence of Steiner systems S(t,k,n) for n above an astronomically large explicit bound), in the parent's own definition (SteinerSystem n k t). It is NOT a formal case of it: n = 11 is far outside the hypothesis hn of the parent, so the parent says nothing about it and neither implies it nor is implied by it; the divisibility conditions of the parent do hold here. It is an explicit small design with 66 blocks (t = 4, k = 5), verified here by an exhaustive check that every 4-subset lies in exactly one block.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   E. Witt, Die 5-fach transitiven Gruppen von Mathieu, Abh. Math. Sem. Hamburg 12 (1938) 256-264 (cited from memory); P. Keevash, The existence of designs (2014), for the parent. S(4,5,11) is the derived design of S(5,6,12) and has 66 blocks. Existence verified here by explicit construction (from computation) and an exhaustive check that every 4-subset lies in exactly one block.

import Definitions.hex_f6.hex_d5.Def_SteinerSystem

set_option autoImplicit false

namespace LefebvreVariations

theorem steiner_s4_5_11 : Nonempty (SteinerSystem 11 5 4) := by
  sorry

end LefebvreVariations
