-- Prove2me | Theorems.hex_df.hex_88.Thm_AaronsonAmbainis_Bridge_rowBoundPM_iff_printed
-- name    : AaronsonAmbainis.Bridge.rowBoundPM_iff_printed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T23:31:47.273229+00:00
-- url     : https://prove2.me/theorems/df88fbf6-03d6-413c-b8f1-7eabc5ce6333
-- title:
--   Bridge: row Bound PM iff printed
-- statement:
--   The Bridge construction uses the row Bound PM iff printed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/physical-superintelligence/aaronson-ambainis/blob/2a6ceaef872ae993708950f951989134084b851a/AaronsonAmbainis/Bridge/PaperTheorems.lean#L80-L82
-- source:
--   https://github.com/physical-superintelligence/aaronson-ambainis/blob/2a6ceaef872ae993708950f951989134084b851a/AaronsonAmbainis/Bridge/PaperTheorems.lean#L80-L82

import Definitions.hex_9c.hex_a5.Def_AaronsonAmbainis_RowDefs
import Definitions.hex_16.hex_ed.Def_AaronsonAmbainis_Level_Increments
import Definitions.hex_c2.hex_10.Def_AaronsonAmbainis_Average_Influence
import Definitions.hex_9b.hex_f3.Def_AaronsonAmbainis_Bridge_PrintedAA
import Definitions.hex_8d.hex_35.Def_AaronsonAmbainis_Bridge_PaperTheorems
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem AaronsonAmbainis.Bridge.rowBoundPM_iff_printed : RowBoundPM ↔ RowBoundPMPrinted := by sorry
