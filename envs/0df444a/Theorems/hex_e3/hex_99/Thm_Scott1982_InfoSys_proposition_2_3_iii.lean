-- Prove2me | Theorems.hex_e3.hex_99.Thm_Scott1982_InfoSys_proposition_2_3_iii
-- name    : Scott1982.InfoSys.proposition_2_3_iii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:00.311843+00:00
-- url     : https://prove2.me/theorems/e399ec55-d6f1-599c-9a6a-b807f4f7ab67
-- title:
--   Info Sys: proposition 2 3 iii
-- statement:
--   **Proposition 2.3(iii).** `u ⊢ u`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L53-L54
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L53-L54

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.proposition_2_3_iii {u : Finset α} (hu : u ∈ sys.Con) : sys.EntSet u u := by sorry
