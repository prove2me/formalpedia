-- Prove2me | Theorems.hex_fa.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_isNefH_line
-- name    : GlobalTheory.CompanionTheory.Ar.Small.LineModel.isNefH_line
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:49:11.028296+00:00
-- url     : https://prove2.me/theorems/faca32dc-05d0-5612-8b99-30cc5c2a02e3
-- title:
--   Line Model: is Nef H line
-- statement:
--   The Line Model construction uses the is Nef H line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/HasMultiplierLine.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/HasMultiplierLine.lean#L108-L111

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.LineModel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel
open ProjLine

theorem GlobalTheory.CompanionTheory.Ar.Small.LineModel.isNefH_line : IsNefH (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) fsLine1 := by sorry
