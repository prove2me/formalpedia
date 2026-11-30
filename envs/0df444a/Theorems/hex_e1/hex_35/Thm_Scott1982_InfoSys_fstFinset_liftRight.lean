-- Prove2me | Theorems.hex_e1.hex_35.Thm_Scott1982_InfoSys_fstFinset_liftRight
-- name    : Scott1982.InfoSys.fstFinset_liftRight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:11.373997+00:00
-- url     : https://prove2.me/theorems/e1355979-f82f-519e-acd4-38603c08fe19
-- title:
--   Info Sys: fst Finset lift Right
-- statement:
--   The Info Sys construction uses the fst Finset lift Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L137-L144
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L137-L144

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

theorem Scott1982.InfoSys.fstFinset_liftRight (w : Finset β) :
    fstFinset A B (liftRight A B w) ⊆ ({A.bot} : Finset α) := by sorry
