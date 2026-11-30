-- Prove2me | Theorems.hex_e5.hex_a5.Thm_Scott1982_InfoSys_botElement_le
-- name    : Scott1982.InfoSys.botElement_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:11:31.365145+00:00
-- url     : https://prove2.me/theorems/e5a53256-0ec0-51d8-9564-bdbc00fb6d05
-- title:
--   Info Sys: bot Element le
-- statement:
--   `⊥` is least.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid33.lean#L43-L51
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid33.lean#L43-L51

import Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.botElement_le (x : sys.Element) : sys.botElement ≤ x := by sorry
