-- Prove2me | Theorems.hex_de.hex_cf.Thm_Scott1980_Neighborhood_atomU_invariant
-- name    : Scott1980.Neighborhood.atomU_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:38.612539+00:00
-- url     : https://prove2.me/theorems/decf7ed1-35b6-4358-a0b1-fdbab52a1f60
-- title:
--   Neighborhood: atom U invariant
-- statement:
--   **The core invariant of Scott's back-and-forth construction**, proved by a single induction on
--   `n` alongside `split`'s spec: at every depth `n` and for every sign sequence `δ`,
--   (a) the atom-matching invariant `(■)` (`genAtom X Δ δ n = ∅ ↔ atomU split X Δ δ n = ∅`),
--   (b) `atomU split X Δ δ n` is either empty or a genuine `U`-neighbourhood, and
--   (c) **pairwise disjointness**: atoms for sign sequences disagreeing somewhere below `n` are
--   disjoint on the `U`-side. (c) is what lets `Yseq` (below) recover a *closed-form* recursive
--   description of `atomU`, exactly mirroring `genAtom`'s.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L284-L348
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L284-L348

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit

theorem Scott1980.Neighborhood.atomU_invariant :
    ∀ n, (∀ δ, genAtom X Δ δ n = ∅ ↔ atomU split X Δ δ n = ∅) ∧
      (∀ δ, atomU split X Δ δ n = ∅ ∨ U.mem (atomU split X Δ δ n)) ∧
      (∀ δ δ', (∃ i < n, δ i ≠ δ' i) →
        atomU split X Δ δ n ∩ atomU split X Δ δ' n = ∅) := by sorry
