-- Prove2me | Theorems.hex_f3.hex_a4.Thm_Scott1980_Neighborhood_stateRem_atomUCodeState
-- name    : Scott1980.Neighborhood.stateRem_atomUCodeState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:56:56.407417+00:00
-- url     : https://prove2.me/theorems/f3a46091-626e-5338-8d8e-78d4e948183f
-- title:
--   Neighborhood: state Rem atom UCode State
-- statement:
--   The unconsumed bit-source at depth `n` is exactly `k / 2 ^ n` (peeled one bit at a time).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L358-L365
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L358-L365

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.stateRem_atomUCodeState (k n : ℕ) : stateRem (atomUCodeState P (Nat.pair k n)) = k / 2 ^ n := by sorry
