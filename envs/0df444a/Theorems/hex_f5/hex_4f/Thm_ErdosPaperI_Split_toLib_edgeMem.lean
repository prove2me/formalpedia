-- Prove2me | Theorems.hex_f5.hex_4f.Thm_ErdosPaperI_Split_toLib_edgeMem
-- name    : ErdosPaperI.Split.toLib_edgeMem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:50:19.102588+00:00
-- url     : https://prove2.me/theorems/f54f5ba4-b7e4-5a66-a176-212c6b131904
-- title:
--   Split: to Lib edge Mem
-- statement:
--   Transfer of the edge–triangle incidence along `Split.toLib`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L114-L117
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L114-L117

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

theorem ErdosPaperI.Split.toLib_edgeMem (G : Split) (e : G.Edge) (T : G.Triangle) :
    G.toLib.edgeMem e T ↔ G.edgeMem e T := by sorry
