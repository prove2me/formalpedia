-- Prove2me | Theorems.hex_f1.hex_74.Thm_MacMahon_total_cols
-- name    : MacMahon.total_cols
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:58:06.367705+00:00
-- url     : https://prove2.me/theorems/f174658b-594a-58b7-9385-3fcabbc4ed62
-- title:
--   Mac Mahon: total cols
-- statement:
--   The Mac Mahon construction uses the total cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L29-L31
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Arithmetic.lean#L29-L31

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem MacMahon.total_cols (a : Inventory) : total a = ∑ j, col a j := by sorry
