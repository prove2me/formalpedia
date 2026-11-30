-- Prove2me | Theorems.hex_ed.hex_8d.Thm_Scott1982_InfoSys_le_join_right
-- name    : Scott1982.InfoSys.le_join_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:15:06.098878+00:00
-- url     : https://prove2.me/theorems/ed8d842b-7aa1-509a-a708-57410835b5b1
-- title:
--   Info Sys: le join right
-- statement:
--   The Info Sys construction uses the le join right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L153-L155
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L153-L155

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.le_join_right (x y : sys.Element)
    (h : sys.IsFinitelyConsistent (x.carrier ∪ y.carrier)) : y ≤ sys.join x y h := by sorry
