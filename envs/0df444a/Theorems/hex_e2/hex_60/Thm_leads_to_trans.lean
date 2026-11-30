-- Prove2me | Theorems.hex_e2.hex_60.Thm_leads_to_trans
-- name    : leads_to_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T04:28:29.245356+00:00
-- url     : https://prove2.me/theorems/e26085e3-dae6-4a7b-a49c-ade6d624ff79
-- title:
--   leads to trans: leads to trans
-- statement:
--   The leads to trans construction uses the leads to trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ctchou/AutomataTheory/blob/f196548710ce1ba8e7d4aa73b1cf846248ecfcb8/AutomataTheory/Sequences/Temporal.lean#L38-L45
-- source:
--   https://github.com/ctchou/AutomataTheory/blob/f196548710ce1ba8e7d4aa73b1cf846248ecfcb8/AutomataTheory/Sequences/Temporal.lean#L38-L45

import Definitions.hex_b3.hex_d9.Def_AutomataTheory_Sequences_Basic
import Definitions.hex_80.hex_d5.Def_AutomataTheory_Sequences_Temporal
set_option autoImplicit true
open Function Set Filter Stream'
variable {X : Type*} {xs : Stream' X}

theorem leads_to_trans {p q r : Set X}
    (h1 : LeadsTo xs p q) (h2 : LeadsTo xs q r) : LeadsTo xs p r := by sorry
