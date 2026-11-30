-- Prove2me | Theorems.hex_e1.hex_40.Thm_Scott1982_InfoSys_subset_deductiveClosure
-- name    : Scott1982.InfoSys.subset_deductiveClosure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:12:35.28114+00:00
-- url     : https://prove2.me/theorems/e14095a4-4928-5a6c-b0b9-d3d86c62c08d
-- title:
--   Info Sys: subset deductive Closure
-- statement:
--   The Info Sys construction uses the subset deductive Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L84-L95
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L84-L95

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.subset_deductiveClosure (U : Set α) (hU : sys.IsFinitelyConsistent U) :
    U ⊆ (sys.deductiveClosure U hU).carrier := by sorry
