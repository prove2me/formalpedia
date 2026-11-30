-- Prove2me | Theorems.hex_f8.hex_13.Thm_Scott1982_InfoSys_familySup_le
-- name    : Scott1982.InfoSys.familySup_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:11.935329+00:00
-- url     : https://prove2.me/theorems/f8136750-8b32-5a42-9b13-bcf9e193fe3e
-- title:
--   Info Sys: family Sup le
-- statement:
--   The Info Sys construction uses the family Sup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L112-L121
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L112-L121

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.familySup_le (S : Set sys.Element)
    (hU : sys.IsFinitelyConsistent (sys.familyUnionCarrier S)) {z : sys.Element}
    (h : ∀ x ∈ S, x ≤ z) : sys.familySup S hU ≤ z := by sorry
