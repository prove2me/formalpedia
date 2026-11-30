-- Prove2me | Theorems.hex_ff.hex_95.Thm_PvsNP_adaptive_local_seed_failure_count
-- name    : PvsNP.adaptive_local_seed_failure_count
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T20:15:04.732961+00:00
-- url     : https://prove2.me/theorems/ff954634-fbd5-4e46-a9a5-677db6e45fc0
-- title:
--   Counting seed failures after an adaptive history
-- statement:
--   For each possible past, at most c new seeds cause a designated failure. In the set of triples consisting of a past, a new seed and an arbitrary future, the failure count is at most the past count times c times the future count.
-- source:
--   Counting first collisions when comparison masks are sampled after the current candidate row is chosen.

import Mathlib

theorem PvsNP.adaptive_local_seed_failure_count {Past Seed Future : Type*}
    [Fintype Past] [Fintype Seed] [Fintype Future] [DecidableEq Seed]
    (bad : Past → Finset Seed) (cap : ℕ) (bounded : ∀ past, (bad past).card ≤ cap) :
    (Finset.univ.filter (fun x : Past × Seed × Future => x.2.1 ∈ bad x.1)).card ≤
      Fintype.card Past * cap * Fintype.card Future := by sorry
