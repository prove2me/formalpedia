-- Prove2me | Theorems.hex_e0.hex_00.Thm_GlobalTheory_CompanionTheory_RgHeA_TMapPf_tMap
-- name    : GlobalTheory.CompanionTheory.RgHeA.TMapPf.tMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:13:46.275745+00:00
-- url     : https://prove2.me/theorems/e0004b75-55d0-5044-8a60-4641a07f14fc
-- title:
--   TMap Pf: t Map
-- statement:
--   The TMap Pf construction uses the t Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMatrixCoefficientIntertwiner.lean#L136-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMatrixCoefficientIntertwiner.lean#L136-L154

import Mathlib
import Definitions.hex_7d.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_EigA
import Definitions.hex_6d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntegrableSquareStatement
import Definitions.hex_a3.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMatrixCoefficientIntertwiner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods PositivityTheory.RgHe.A
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA GlobalTheory.CompanionTheory.RgHeA.TMapPf

theorem GlobalTheory.CompanionTheory.RgHeA.TMapPf.tMap : TMap := by sorry
