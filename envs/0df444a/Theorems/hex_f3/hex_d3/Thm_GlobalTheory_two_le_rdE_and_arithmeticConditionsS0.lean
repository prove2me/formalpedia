-- Prove2me | Theorems.hex_f3.hex_d3.Thm_GlobalTheory_two_le_rdE_and_arithmeticConditionsS0
-- name    : GlobalTheory.two_le_rdE_and_arithmeticConditionsS0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:51:35.197784+00:00
-- url     : https://prove2.me/theorems/f3d32adf-1dcc-5476-a9cf-f6cffa48449f
-- title:
--   Global Theory: two le rd E and arithmetic Conditions S0
-- statement:
--   The Global Theory construction uses the two le rd E and arithmetic Conditions S0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoLeRootDiscriminantAndSplitArithmeticCondition.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoLeRootDiscriminantAndSplitArithmeticCondition.lean#L6-L10

import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Definitions.hex_3a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoLeRootDiscriminantAndSplitArithmeticCondition
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory

theorem GlobalTheory.two_le_rdE_and_arithmeticConditionsS0 : ∀ D : D7, 2 ≤ D.host.rdE ∧ ArithmeticConditionsOfDatum D := by sorry
