-- Prove2me | Theorems.hex_9c.hex_87.Thm_CityMD_tree_extract
-- name    : CityMD.tree_extract
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T23:50:52.635964+00:00
-- url     : https://prove2.me/theorems/9c87e555-a1fc-58db-94d4-01c519e00c30
-- title:
--   Merkle trees are collision resistant
-- statement:
--   One oracle program, making at most $2(2^d-1)$ node calls, turns two distinct leaf vectors of a depth-$d$ Merkle tree with the same root into a collision of the node function.

import Mathlib
import Definitions.hex_b2.hex_cf.Def_CityMD

open Cryptography.MerkleDamgard CityMD

/-- Merkle trees are collision resistant: one oracle program, making at most
`2 (2 ^ d - 1)` node calls, turns two different leaf vectors with the same root
into a collision of the node function. -/
theorem CityMD.tree_extract {S : Type} [DecidableEq S] :
    ∃ E : (d : ℕ) → (Fin (2 ^ d) → S) → (Fin (2 ^ d) → S) →
        OComp (S × S) S (Option ((S × S) × (S × S))),
      ∀ (g : S → S → S) (d : ℕ) (x y : Fin (2 ^ d) → S),
        (E d x y).queries (uncurried g) ≤ 2 * (2 ^ d - 1) ∧
        (x ≠ y → tree g d x = tree g d y →
          ∃ p q, (E d x y).run (uncurried g) = some (p, q) ∧ p ≠ q ∧
            uncurried g p = uncurried g q) := by sorry
