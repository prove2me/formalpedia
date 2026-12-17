-- Prove2me | Theorems.hex_f7.hex_8c.Thm_GlobalTheory_T_chartsReadingStep_moveBasePoints_one_offLevelPrime
-- name    : GlobalTheory.T.chartsReadingStep_moveBasePoints_one_offLevelPrime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:30:15.043703+00:00
-- url     : https://prove2.me/theorems/f78c6e00-4a6d-5f61-b741-ed6c4b1bbb90
-- title:
--   T: charts Reading Step move Base Points one off Level Prime
-- statement:
--   The T construction uses the charts Reading Step move Base Points one off Level Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartsReadingStepMoveBasePointsOneOffLevelPrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartsReadingStepMoveBasePointsOneOffLevelPrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartsReadingStepMoveBasePointsOneOffLevelPrime
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_3e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartsReadingStepMoveBasePointsOneOffLevelPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chartsReadingStep_moveBasePoints_one_offLevelPrime : GlobalTheory.TwU.AtTrue.ReadsMove := by sorry
