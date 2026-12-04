-- Prove2me | Theorems.hex_f2.hex_5f.Thm_UpperTheory_growth_of_siegel_height
-- name    : UpperTheory.growth_of_siegel_height
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:05:33.225609+00:00
-- url     : https://prove2.me/theorems/f25fc8df-92cb-5808-aae2-b71f3ea0018b
-- title:
--   Upper Theory: growth of siegel height
-- statement:
--   The Upper Theory construction uses the growth of siegel height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/GrowthOfSiegelHeight.lean#L44-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/GrowthOfSiegelHeight.lean#L44-L65

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_e7.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicHeightGeArchOpNorm
import Definitions.hex_d3.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelSetInterTranslateFinite
import Definitions.hex_2e.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GrowthOfSiegelHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb

theorem UpperTheory.growth_of_siegel_height :
    UpperTheory.V.Fb.SiegelHeight → UpperTheory.V.Fb.GrowthTo := by sorry
