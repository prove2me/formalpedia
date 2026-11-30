-- Prove2me | Theorems.hex_f5.hex_f1.Thm_Scott1982_InfoSys_mem_basicOpen
-- name    : Scott1982.InfoSys.mem_basicOpen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:18:34.382561+00:00
-- url     : https://prove2.me/theorems/f5f12a6f-8ead-5790-a3bf-b5785650ec89
-- title:
--   Info Sys: mem basic Open
-- statement:
--   The Info Sys construction uses the mem basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid46.lean#L32-L33
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid46.lean#L32-L33

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
import Definitions.hex_71.hex_f4.Def_Scott1982_Factoid46
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem Scott1982.InfoSys.mem_basicOpen {A : InfoSys α} {u : Finset α} {x : A.Element} :
    x ∈ A.basicOpen u ↔ ↑u ⊆ x.carrier := by sorry
