-- Prove2me | Theorems.hex_f2.hex_dc.Thm_UpperTheory_CBC_SConjSpaceR_holds
-- name    : UpperTheory.CBC.SConjSpaceR_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:29:56.202665+00:00
-- url     : https://prove2.me/theorems/f2dcdc16-536c-5dab-8d03-a463674c449a
-- title:
--   CBC: SConj Space R holds
-- statement:
--   The CBC construction uses the SConj Space R holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceR.lean#L533-L542
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceR.lean#L533-L542

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_38.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSpaceR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Topology Matrix
open scoped ContDiff RestrictedProduct
open UpperTheory.CBC.SConjSpaceRAux

theorem UpperTheory.CBC.SConjSpaceR_holds : UpperTheory.CBC.SConjSpaceR := by sorry
