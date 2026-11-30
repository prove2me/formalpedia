-- Prove2me | Theorems.hex_e8.hex_88.Thm_ErdosPaperI_Split_toLib_feasiblePacking
-- name    : ErdosPaperI.Split.toLib_feasiblePacking
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:50:44.822932+00:00
-- url     : https://prove2.me/theorems/e88870e4-86b0-4cc8-8bc4-2b760091e580
-- title:
--   Split: to Lib feasible Packing
-- statement:
--   Transfer of feasibility of a packing along `Split.toLib`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L120-L130
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L120-L130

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

theorem ErdosPaperI.Split.toLib_feasiblePacking (G : Split) (w : G.Triangle → ℝ) :
    G.toLib.FeasiblePacking w ↔ G.FeasiblePacking w := by sorry
