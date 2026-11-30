-- Prove2me | Theorems.hex_f5.hex_d0.Thm_Scott1982_InfoSys_SumCon_liftSumRight
-- name    : Scott1982.InfoSys.SumCon_liftSumRight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:41.617605+00:00
-- url     : https://prove2.me/theorems/f5d00ea5-aba1-4005-bddc-c8c018eca2e6
-- title:
--   Info Sys: Sum Con lift Sum Right
-- statement:
--   The Info Sys construction uses the Sum Con lift Sum Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L139-L141
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L139-L141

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

theorem Scott1982.InfoSys.SumCon_liftSumRight {w : Finset β} (hw : w ∈ B.Con) :
    SumCon A B (liftSumRight (α := α) w) := by sorry
