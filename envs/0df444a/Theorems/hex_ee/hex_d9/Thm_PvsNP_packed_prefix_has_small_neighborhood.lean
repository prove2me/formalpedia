-- Prove2me | Theorems.hex_ee.hex_d9.Thm_PvsNP_packed_prefix_has_small_neighborhood
-- name    : PvsNP.packed_prefix_has_small_neighborhood
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T00:34:45.216285+00:00
-- url     : https://prove2.me/theorems/eed96d93-2d30-4c9f-a44d-46f2a92661f5
-- title:
--   One separated prefix has at most the average number of nearby candidates
-- statement:
--   Let a nonempty finite set of Boolean prefixes have pairwise Hamming distance greater than twice a given radius. In any finite candidate family with a prefix associated to each candidate, some member of the separated set has at most the total number of candidates divided by the number of separated prefixes within its radius.
-- source:
--   Counting candidates near a packing of feasible prefixes in the one-way truth-table model.

import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem PvsNP.packed_prefix_has_small_neighborhood {Position Candidate : Type}
    [Fintype Position] [DecidableEq Position]
    (prefixes : Finset (Position → Bool)) (candidates : Finset Candidate)
    (view : Candidate → Position → Bool) (radius : ℕ)
    (nonempty : prefixes.Nonempty)
    (separated : ∀ a ∈ prefixes, ∀ b ∈ prefixes, a ≠ b → 2 * radius < hammingDist a b) :
    ∃ a ∈ prefixes, prefixes.card *
      (candidates.filter fun c => hammingDist a (view c) ≤ radius).card ≤ candidates.card := by sorry
