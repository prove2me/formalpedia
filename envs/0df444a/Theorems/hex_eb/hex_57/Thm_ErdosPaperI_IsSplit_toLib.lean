-- Prove2me | Theorems.hex_eb.hex_57.Thm_ErdosPaperI_IsSplit_toLib
-- name    : ErdosPaperI.IsSplit.toLib
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:50:50.815475+00:00
-- url     : https://prove2.me/theorems/eb57b4e3-40b9-47f9-8956-c96c5c53984a
-- title:
--   Is Split: to Lib
-- statement:
--   A split partition of `G` is a split partition in the sense of the library.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L163-L165
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L163-L165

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

theorem ErdosPaperI.IsSplit.toLib {V : Type*} {G : SimpleGraph V} (hG : IsSplit G) : PaperI.IsSplit G := by sorry
