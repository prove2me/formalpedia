-- Prove2me | Theorems.hex_e2.hex_5f.Thm_Scott1982_InfoSys_ApproximableMap_copairMap_unique
-- name    : Scott1982.InfoSys.ApproximableMap.copairMap_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:18:26.56581+00:00
-- url     : https://prove2.me/theorems/e25fa8fc-fc5c-517d-aea1-cd038202fe18
-- title:
--   Approximable Map: copair Map unique
-- statement:
--   Uniqueness of copairing (Scott Prop 6.4).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L766-L831
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L766-L831

import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_c5.hex_6d.Def_Scott1982_Proposition64
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)
set_option linter.unusedSectionVars false
open Scott1982.InfoSys.ApproximableMap
variable {C : InfoSys γ}

theorem Scott1982.InfoSys.ApproximableMap.copairMap_unique (f : ApproximableMap A C) (g : ApproximableMap B C)
    (h : ApproximableMap (sumSystem A B) C)
    (hinl : comp h (inlMap A B) = f) (hinr : comp h (inrMap A B) = g)
    (hbot : h.toElement (sumSystem A B).botElement = C.botElement) :
    h = copairMap A B f g := by sorry
