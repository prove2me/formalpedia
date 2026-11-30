-- Prove2me | Theorems.hex_fa.hex_28.Thm_Scott1982_InfoSys_exists_join_iff
-- name    : Scott1982.InfoSys.exists_join_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:26.368574+00:00
-- url     : https://prove2.me/theorems/fa285207-1f43-582b-9e48-0c561cb9154e
-- title:
--   Info Sys: exists join iff
-- statement:
--   Binary join exists iff some element bounds both.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L170-L180
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L170-L180

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.exists_join_iff (x y : sys.Element) :
    (∃ z : sys.Element, x ≤ z ∧ y ≤ z) ↔
      Nonempty (sys.IsFinitelyConsistent (x.carrier ∪ y.carrier)) := by sorry
