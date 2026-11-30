-- Prove2me | Theorems.hex_f5.hex_72.Thm_Scott1982_InfoSys_LamEntN_mono
-- name    : Scott1982.InfoSys.LamEntN_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:19:20.692447+00:00
-- url     : https://prove2.me/theorems/f572b701-9339-5567-b158-b3897557c80f
-- title:
--   Info Sys: Lam Ent N mono
-- statement:
--   The Info Sys construction uses the Lam Ent N mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L660-L664
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L660-L664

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

theorem Scott1982.InfoSys.LamEntN_mono {n m : ℕ} (hmn : n ≤ m) {u : Finset (RawLamToken α)}
    {t : RawLamToken α} (ht : LamEntN A n u t) : LamEntN A m u t := by sorry
