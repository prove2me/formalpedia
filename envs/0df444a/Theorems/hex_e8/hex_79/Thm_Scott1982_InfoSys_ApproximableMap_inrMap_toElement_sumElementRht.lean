-- Prove2me | Theorems.hex_e8.hex_79.Thm_Scott1982_InfoSys_ApproximableMap_inrMap_toElement_sumElementRht
-- name    : Scott1982.InfoSys.ApproximableMap.inrMap_toElement_sumElementRht
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:57.548144+00:00
-- url     : https://prove2.me/theorems/e879967a-5e25-5e16-b9cc-06c212908d19
-- title:
--   Approximable Map: inr Map to Element sum Element Rht
-- statement:
--   The Approximable Map construction uses the inr Map to Element sum Element Rht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L565-L602
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L565-L602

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

theorem Scott1982.InfoSys.ApproximableMap.inrMap_toElement_sumElementRht (z : (sumSystem A B).Element)
    (y0 : β) (hy0 : SumToken.right y0 ∈ z.carrier) :
    (inrMap A B).toElement (sumElementRht A B z y0 hy0) = z := by sorry
