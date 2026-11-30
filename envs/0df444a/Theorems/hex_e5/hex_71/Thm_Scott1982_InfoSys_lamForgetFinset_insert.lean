-- Prove2me | Theorems.hex_e5.hex_71.Thm_Scott1982_InfoSys_lamForgetFinset_insert
-- name    : Scott1982.InfoSys.lamForgetFinset_insert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:24:19.142122+00:00
-- url     : https://prove2.me/theorems/e571cb30-52f3-5257-81b1-03c3c819902e
-- title:
--   Info Sys: lam Forget Finset insert
-- statement:
--   The Info Sys construction uses the lam Forget Finset insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L975-L988
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L975-L988

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem Scott1982.InfoSys.lamForgetFinset_insert (u : Finset (LamToken A)) (p : LamToken A) :
    lamForgetFinset A (insert p u) = insert p.val (lamForgetFinset A u) := by sorry
