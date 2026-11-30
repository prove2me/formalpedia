-- Prove2me | Theorems.hex_e7.hex_79.Thm_UpperTheory_V_Lit_Dr_paramSmooth
-- name    : UpperTheory.V.Lit.Dr.paramSmooth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:34:04.15258+00:00
-- url     : https://prove2.me/theorems/e7799226-d897-56a9-a130-598cd11463b9
-- title:
--   Dr: param Smooth
-- statement:
--   The Dr construction uses the param Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/ParamSmooth.lean#L8-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/ParamSmooth.lean#L8-L60

import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_c9.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_ParamSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr

theorem UpperTheory.V.Lit.Dr.paramSmooth : ParamSmooth := by sorry
