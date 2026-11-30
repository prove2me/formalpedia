-- Prove2me | Theorems.hex_f6.hex_be.Thm_Scott1982_InfoSys_SumCon_liftSumLeft
-- name    : Scott1982.InfoSys.SumCon_liftSumLeft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:38.927038+00:00
-- url     : https://prove2.me/theorems/f6beb64b-1890-5306-af93-1e3eef0fcade
-- title:
--   Info Sys: Sum Con lift Sum Left
-- statement:
--   The Info Sys construction uses the Sum Con lift Sum Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L135-L137
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition64.lean#L135-L137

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

theorem Scott1982.InfoSys.SumCon_liftSumLeft {v : Finset α} (hv : v ∈ A.Con) :
    SumCon A B (liftSumLeft (β := β) v) := by sorry
