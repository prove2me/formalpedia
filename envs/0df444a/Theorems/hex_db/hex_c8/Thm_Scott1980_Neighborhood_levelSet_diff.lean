-- Prove2me | Theorems.hex_db.hex_c8.Thm_Scott1980_Neighborhood_levelSet_diff
-- name    : Scott1980.Neighborhood.levelSet_diff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:27.05682+00:00
-- url     : https://prove2.me/theorems/dbc80291-40c1-5545-87c6-23da31c00bf6
-- title:
--   Neighborhood: level Set diff
-- statement:
--   **`levelSet` is closed under set-difference, unconditionally** — mirrors `levelSet_inter`
--   exactly, combining `upsample`-to-a-common-level with the "and-not" bit identity
--   `testBit_xor_and_self` in place of plain `&&&`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L108-L118
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L108-L118

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.levelSet_diff (k₁ m₁ k₂ m₂ : ℕ) :
    levelSet k₁ m₁ \ levelSet k₂ m₂
      = levelSet (max k₁ k₂)
          (let a := upsample k₁ (max k₁ k₂) m₁
           let b := upsample k₂ (max k₁ k₂) m₂
           a ^^^ (a &&& b)) := by sorry
