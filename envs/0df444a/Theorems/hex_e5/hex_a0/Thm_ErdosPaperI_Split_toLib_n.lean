-- Prove2me | Theorems.hex_e5.hex_a0.Thm_ErdosPaperI_Split_toLib_n
-- name    : ErdosPaperI.Split.toLib_n
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:01.926972+00:00
-- url     : https://prove2.me/theorems/e5a09637-4e43-5656-bcd5-e238d9fc2511
-- title:
--   Split: to Lib n
-- statement:
--   Transfer of the vertex count along `Split.toLib`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L140-L140
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L140-L140

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι

theorem ErdosPaperI.Split.toLib_n (G : Split) : G.toLib.n = G.n := by sorry
