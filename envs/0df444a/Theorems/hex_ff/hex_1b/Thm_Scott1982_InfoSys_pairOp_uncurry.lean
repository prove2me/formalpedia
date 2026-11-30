-- Prove2me | Theorems.hex_ff.hex_1b.Thm_Scott1982_InfoSys_pairOp_uncurry
-- name    : Scott1982.InfoSys.pairOp_uncurry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:22:05.345885+00:00
-- url     : https://prove2.me/theorems/ff1b0bd1-da8b-42a9-84bf-8b67538e4fc6
-- title:
--   Info Sys: pair Op uncurry
-- statement:
--   The Info Sys construction uses the pair Op uncurry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L110-L114
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L110-L114

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d0.hex_31.Def_Scott1982_Factoid76
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open ApproximableMap
set_option linter.unusedSectionVars false
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)

theorem Scott1982.InfoSys.pairOp_uncurry :
    uncurryMap (productSystem (functionSystem C A) (functionSystem C B)) C (productSystem A B)
      (pairOp A B C) =
      pairOpUncurry A B C := by sorry
