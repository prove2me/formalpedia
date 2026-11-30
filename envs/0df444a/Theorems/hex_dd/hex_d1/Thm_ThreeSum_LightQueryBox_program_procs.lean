-- Prove2me | Theorems.hex_dd.hex_d1.Thm_ThreeSum_LightQueryBox_program_procs
-- name    : ThreeSum.LightQueryBox.program_procs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:03:28.275205+00:00
-- url     : https://prove2.me/theorems/ddd10e95-50bd-4ef5-92ae-11a4962f3a54
-- title:
--   Light Query Box: program procs
-- statement:
--   The Light Query Box construction uses the program procs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightQueryBox.lean#L134-L135
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightQueryBox.lean#L134-L135

import Definitions.hex_4d.hex_b4.Def_Submission_ThreeSum_LightStageLookup
import Definitions.hex_14.hex_df.Def_Submission_ThreeSum_LightMaskMinimum
import Definitions.hex_78.hex_c5.Def_Submission_ThreeSum_MaskDifference
import Definitions.hex_f9.hex_23.Def_Submission_ThreeSum_LightQueryBox
import Theorems.hex_ae.hex_76.Thm_ThreeSum_LightBoxStages_program_procs
import Theorems.hex_bb.hex_9f.Thm_ThreeSum_LightDownsetAddress_program_procs
import Theorems.hex_5d.hex_8b.Thm_ThreeSum_LightDownsetSize_program_procs
import Theorems.hex_83.hex_35.Thm_ThreeSum_LightStageLookup_program_procs
import Theorems.hex_ce.hex_6c.Thm_ThreeSum_LightSubsetSetup_program_procs
import Theorems.hex_6c.hex_ca.Thm_ThreeSum_LightZetaCell_program_procs
import Theorems.hex_20.hex_73.Thm_ThreeSum_LightZetaPass_program_procs
import Theorems.hex_41.hex_98.Thm_ThreeSum_LightZetaStages_program_procs

set_option autoImplicit false
open ThreeSum ThreeSum.LightQueryBox
open Light ThreeSum.SubsetAddress ThreeSum.MaskDifference
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightQueryBox.program_procs : LightSubsetSetup.Procs program 5 6 7 12 13 8 9 := by sorry
