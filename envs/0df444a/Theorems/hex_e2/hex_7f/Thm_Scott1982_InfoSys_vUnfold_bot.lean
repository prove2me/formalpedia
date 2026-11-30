-- Prove2me | Theorems.hex_e2.hex_7f.Thm_Scott1982_InfoSys_vUnfold_bot
-- name    : Scott1982.InfoSys.vUnfold_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:59.943154+00:00
-- url     : https://prove2.me/theorems/e27fc5c2-9dae-4ed6-b500-91a66ad23663
-- title:
--   Info Sys: v Unfold bot
-- statement:
--   The Info Sys construction uses the v Unfold bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L373-L373
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid83.lean#L373-L373

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem Scott1982.InfoSys.vUnfold_bot : vUnfold .bot = prodBot vSystem vSystem := by sorry
