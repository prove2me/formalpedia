-- Prove2me | Theorems.hex_fa.hex_18.Thm_PvsNP_disjoint_change_distance
-- name    : PvsNP.disjoint_change_distance
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T06:09:48.441512+00:00
-- url     : https://prove2.me/theorems/fa18682e-12d9-47ee-b9af-06e55f398623
-- title:
--   Disjoint input changes charge shared and output-local queries
-- statement:
--   Each input change is supported on its own set of coordinates, and these sets are pairwise disjoint. A changed output must touch the support using either a shared query or one of its local queries. If each change alters at least d output positions, then the number of changes times d is at most the number of shared queries times d plus the total number of local queries.
-- source:
--   Query-distance bound for exact-to-gap MCSP encodings, including residual changes that preserve a fixed linear sketch.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

set_option autoImplicit false

theorem PvsNP.disjoint_change_distance {Direction Position Output : Type}
    [DecidableEq Position] [DecidableEq Output]
    (directions : Finset Direction) (outputs : Finset Output)
    (support : Direction → Finset Position) (shared : Finset Position)
    (localReads : Output → Finset Position) (changes : Direction → Output → Bool)
    (distance : ℕ)
    (separate : ∀ a ∈ directions, ∀ b ∈ directions, a ≠ b →
      Disjoint (support a) (support b))
    (covered : ∀ a ∈ directions, ∀ j ∈ outputs, changes a j = true →
      ¬Disjoint (support a) (shared ∪ localReads j))
    (far : ∀ a ∈ directions, distance ≤ (outputs.filter fun j => changes a j = true).card) :
    directions.card * distance ≤ shared.card * distance + ∑ j ∈ outputs, (localReads j).card := by sorry
