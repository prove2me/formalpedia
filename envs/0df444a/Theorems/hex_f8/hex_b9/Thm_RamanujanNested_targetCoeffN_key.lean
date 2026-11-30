-- Prove2me | Theorems.hex_f8.hex_b9.Thm_RamanujanNested_targetCoeffN_key
-- name    : RamanujanNested.targetCoeffN_key
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:03.342837+00:00
-- url     : https://prove2.me/theorems/f8b999bf-d0f0-5fc6-a28d-d024d0e01f31
-- title:
--   Ramanujan Nested: target Coeff N key
-- statement:
--   The defining fixed-point identity: `1 + a\cdot t = t^n`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L59-L63
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadicalNthRoot.lean#L59-L63

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetCoeffN_key {n : ℕ} {t : ℝ} (ht0 : t ≠ 0) :
    1 + targetCoeffN n t * t = t ^ n := by sorry
