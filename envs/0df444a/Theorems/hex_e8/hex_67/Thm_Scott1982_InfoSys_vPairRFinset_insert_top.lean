-- Prove2me | Theorems.hex_e8.hex_67.Thm_Scott1982_InfoSys_vPairRFinset_insert_top
-- name    : Scott1982.InfoSys.vPairRFinset_insert_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:51.494+00:00
-- url     : https://prove2.me/theorems/e86793cb-1229-53c7-9d35-7fda2029af4b
-- title:
--   Info Sys: v Pair RFinset insert top
-- statement:
--   The Info Sys construction uses the v Pair RFinset insert top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L193-L198
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L193-L198

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem Scott1982.InfoSys.vPairRFinset_insert_top (u : Finset VToken) :
    vPairRFinset (insert (.top : VToken) u) = vPairRFinset u := by sorry
