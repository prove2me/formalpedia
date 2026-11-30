-- Prove2me | Theorems.hex_dd.hex_bd.Thm_Scott1982_InfoSys_not_mem_uForget_top
-- name    : Scott1982.InfoSys.not_mem_uForget_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:59.63214+00:00
-- url     : https://prove2.me/theorems/ddbda5b9-625a-58d4-b84a-d8b4d22cff1f
-- title:
--   Info Sys: not mem u Forget top
-- statement:
--   The Info Sys construction uses the not mem u Forget top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L470-L473
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L470-L473

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem Scott1982.InfoSys.not_mem_uForget_top (u : Finset UToken) : .top ∉ uForgetFinset u := by sorry
