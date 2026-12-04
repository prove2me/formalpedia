-- Prove2me | Theorems.hex_df.hex_aa.Thm_GlobalTheory_CompanionTheory_RgExhUnit_unitIneq
-- name    : GlobalTheory.CompanionTheory.RgExhUnit.unitIneq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:05:05.06832+00:00
-- url     : https://prove2.me/theorems/dfaa984e-c1b7-5665-8fd0-eaa0e4a49cfa
-- title:
--   Rg Exh Unit: unit Ineq
-- statement:
--   The Rg Exh Unit construction uses the unit Ineq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CasApplyOfScalChar.lean#L35-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CasApplyOfScalChar.lean#L35-L68

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_23.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TraceElementsActByGelfandValues
import Definitions.hex_2e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfValTwoEqCvalR
import Definitions.hex_e4.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasApplyOfScalChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Formalism.REAL (GlRel IsUnitary KHighest Cas etr epow)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhUnit

theorem GlobalTheory.CompanionTheory.RgExhUnit.unitIneq : CompanionTheory.RgExh.U.UnitIneq := by sorry
