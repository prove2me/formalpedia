-- Prove2me | Theorems.hex_f3.hex_33.Thm_ChoresWMMS_algorithm_1_run_exists
-- name    : ChoresWMMS.algorithm_1_run_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:21:51.239321+00:00
-- url     : https://prove2.me/theorems/f33300f0-33af-52bd-bcb8-b2d378b89c27
-- title:
--   Algorithm 1 is well defined: every instance has a run
-- statement:
--   Algorithm 1 (Section 4, p. 9) is well defined: on every instance there is a run of the algorithm.
--
--   Let $I$ be any instance with $n\ge1$ agents and items $e_1,\dots,e_m$. Process the items in order $h=1,\dots,m$. In round $h$, let $N_h$ be the set of agents $a$ with $v_a(e_h)\le w_a$ whose cost after the first $h-1$ rounds is still below $3w_a$. If $N_h\neq\emptyset$, give $e_h$ to an agent of $N_h$ with the smallest cost for $e_h$ and, among those, the smallest weight. Otherwise leave $e_h$ unallocated. Then there is an assignment $e_h\mapsto$ (agent or none) that satisfies these rules in every round.
--
--   Every statement about Algorithm 1 on the platform quantifies over all runs, that is, over all tie-breaking choices. This theorem guarantees that such runs exist, so that, combined with Claim 2 and Lemma 1, Algorithm 1 indeed returns a 3-WMMS allocation on canonical instances.
--
--   **Formalization Note** A run is a map `own : Fin m → Option (Fin n)` satisfying `IsAlgorithm1Run I own`, which encodes lines 3–7 of Algorithm 1 with exit at cost $3w_a$. The run is built by iterating the one-round update $m$ times from the empty assignment; the result is a fixed point of the update.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4, Algorithm 1 (Computing 3-WMMS Allocations for Canonical Instances), p. 9, lines 1-9.

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem algorithm_1_run_exists {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) :
    ∃ own : Fin m → Option (Fin n), IsAlgorithm1Run I own  := by sorry

end ChoresWMMS
