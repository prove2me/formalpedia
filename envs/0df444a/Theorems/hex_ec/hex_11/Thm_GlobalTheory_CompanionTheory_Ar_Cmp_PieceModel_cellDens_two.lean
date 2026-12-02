-- Prove2me | Theorems.hex_ec.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PieceModel_cellDens_two
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel.cellDens_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:27:25.928725+00:00
-- url     : https://prove2.me/theorems/ec116d71-5a42-55b5-a29a-26e5caf99702
-- title:
--   Piece Model: cell Dens two
-- statement:
--   The Piece Model construction uses the cell Dens two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/IsEmptyZeroPieces.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/IsEmptyZeroPieces.lean#L33-L46

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Definitions.hex_74.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEmptyZeroPieces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory.CompanionTheory.Ar.PB.LineModel

theorem GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel.cellDens_two (j : ℕ) (q : LowEnt Unit 2 ≃ Fin 1) (z : Fin 1 → ℂ)
    (h : sigForm 2 j 0 + sigForm 2 j 1 * ‖z 0‖ ^ 2 ≠ 0) :
    cellDens j q z = ((sigForm 2 j 0 + sigForm 2 j 1 * ‖z 0‖ ^ 2) ^ 2)⁻¹ := by sorry
