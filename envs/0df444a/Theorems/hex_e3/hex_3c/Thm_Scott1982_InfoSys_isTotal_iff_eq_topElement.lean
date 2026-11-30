-- Prove2me | Theorems.hex_e3.hex_3c.Thm_Scott1982_InfoSys_isTotal_iff_eq_topElement
-- name    : Scott1982.InfoSys.isTotal_iff_eq_topElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:08:49.392482+00:00
-- url     : https://prove2.me/theorems/e33c5e4b-f91a-5f04-b98c-2b2906b341a4
-- title:
--   Info Sys: is Total iff eq top Element
-- statement:
--   The Info Sys construction uses the is Total iff eq top Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L48-L50
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L48-L50

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.isTotal_iff_eq_topElement (h : sys.AllConsistent) {x : sys.Element} :
    sys.IsTotal x ↔ x = sys.topElement h := by sorry
