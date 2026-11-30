-- Prove2me | Theorems.hex_df.hex_b0.Thm_Scott1982_InfoSys_ApproximableMap_toElement_ofScottContinuous
-- name    : Scott1982.InfoSys.ApproximableMap.toElement_ofScottContinuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:18:46.154534+00:00
-- url     : https://prove2.me/theorems/dfb0e7f5-6d93-5f60-a370-4d0802b8df23
-- title:
--   Approximable Map: to Element of Scott Continuous
-- statement:
--   **Factoid 4.6 (←).** Scott-continuous maps recover as `toElement` of the induced
--   approximable relation.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid46.lean#L171-L201
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid46.lean#L171-L201

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
import Definitions.hex_71.hex_f4.Def_Scott1982_Factoid46
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
open Scott1982.InfoSys.ApproximableMap
variable {A : InfoSys α} {B : InfoSys β}

theorem Scott1982.InfoSys.ApproximableMap.toElement_ofScottContinuous (g : ScottContinuous A B) (x : A.Element) :
    (ofScottContinuous g).toElement x = g.toFun x := by sorry
