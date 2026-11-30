-- Prove2me | Theorems.hex_e2.hex_1f.Thm_Scott1982_InfoSys_sndFinset_liftLeft
-- name    : Scott1982.InfoSys.sndFinset_liftLeft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:25.358757+00:00
-- url     : https://prove2.me/theorems/e21fd8dc-efd9-4336-945b-14f1a228c31f
-- title:
--   Info Sys: snd Finset lift Left
-- statement:
--   The Info Sys construction uses the snd Finset lift Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L127-L135
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L127-L135

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)

theorem Scott1982.InfoSys.sndFinset_liftLeft (v : Finset α) :
    sndFinset A B (liftLeft A B v) ⊆ ({B.bot} : Finset β) := by sorry
