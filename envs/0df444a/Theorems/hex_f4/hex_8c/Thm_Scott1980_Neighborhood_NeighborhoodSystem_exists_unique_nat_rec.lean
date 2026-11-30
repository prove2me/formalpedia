-- Prove2me | Theorems.hex_f4.hex_8c.Thm_Scott1980_Neighborhood_NeighborhoodSystem_exists_unique_nat_rec
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.exists_unique_nat_rec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:13:27.034283+00:00
-- url     : https://prove2.me/theorems/f48c5be1-01cc-434a-bebf-9e6596930680
-- title:
--   Neighborhood System: exists unique nat rec
-- statement:
--   **Exercise 4.13(3) (Scott 1981, PRG-19).** For any structured set `⟨Z, z, ·⟩` (`z : Z`,
--   `op : Z → Z`) there is a *unique* `s : ℕ → Z` with `s(0) = z` and `s(n⁺) = (s n)·`. This is the
--   choice-free recursion principle (`Nat.rec`); together with 4.13(1) it eliminates the circularity in
--   the proofs of 4.1 and 4.6.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L105-L112
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L105-L112

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.exists_unique_nat_rec {Z : Type*} (z : Z) (op : Z → Z) :
    ∃! s : ℕ → Z, s 0 = z ∧ ∀ n, s (n + 1) = op (s n) := by sorry
