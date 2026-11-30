-- Prove2me | Theorems.hex_f2.hex_02.Thm_RamanujanNested_tightShift_one
-- name    : RamanujanNested.tightShift_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:04:40.756803+00:00
-- url     : https://prove2.me/theorems/f20278a7-e171-4f35-8e9b-a0a31f459458
-- title:
--   Ramanujan Nested: tight Shift one
-- statement:
--   Sanity check: at `m = 1`, the exact shift is `0`, recovering
--   `LinearChain.lean`'s ceiling exactly.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L84-L90
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L84-L90

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.tightShift_one : tightShift 1 = 0 := by sorry
