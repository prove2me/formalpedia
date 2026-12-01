-- Prove2me | Theorems.hex_ee.hex_d6.Thm_CityMD_extract
-- name    : CityMD.extract
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T23:49:30.646835+00:00
-- url     : https://prove2.me/theorems/eed6b2ff-bfe6-56fe-b5e2-ae35b9bbfc5d
-- title:
--   Black-box collision extraction for Merkle–Damgård
-- statement:
--   One oracle program, making at most $|bs|+|bs'|$ calls to the compression function, turns any two block lists with the same Merkle–Damgård hash, neither a suffix of the other, into a collision of the compression function.

import Mathlib
import Definitions.hex_b2.hex_cf.Def_CityMD

open Cryptography.MerkleDamgard CityMD

/-- Black-box collision extraction: one oracle program, making at most
`|bs| + |bs'|` calls to the compression function, turns any MD collision on
two block lists, neither a suffix of the other, into a compression collision. -/
theorem CityMD.extract {S B : Type} [DecidableEq S] [DecidableEq B] :
    ∃ E : S → List B → List B → OComp (S × B) S (Option ((S × B) × (S × B))),
      ∀ (f : S → B → S) (iv : S) (bs bs' : List B),
        (E iv bs bs').queries (uncurried f) ≤ bs.length + bs'.length ∧
        (hash f iv bs = hash f iv bs' → ¬ bs <:+ bs' → ¬ bs' <:+ bs →
          ∃ p q, (E iv bs bs').run (uncurried f) = some (p, q) ∧ p ≠ q ∧
            uncurried f p = uncurried f q) := by sorry
