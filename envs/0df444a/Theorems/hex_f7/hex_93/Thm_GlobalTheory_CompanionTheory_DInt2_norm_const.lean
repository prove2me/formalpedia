-- Prove2me | Theorems.hex_f7.hex_93.Thm_GlobalTheory_CompanionTheory_DInt2_norm_const
-- name    : GlobalTheory.CompanionTheory.DInt2.norm_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:28.702513+00:00
-- url     : https://prove2.me/theorems/f793258d-51ea-5e4f-ac68-627778c9a982
-- title:
--   DInt2: norm const
-- statement:
--   The DInt2 construction uses the norm const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondWeightIntegralBound.lean#L246-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondWeightIntegralBound.lean#L246-L252

import Mathlib
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentOfParts
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_63.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmicStatement
import Definitions.hex_04.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBoundsStatement
import Definitions.hex_bb.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBoundStatement
import Definitions.hex_f3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondWeightIntegralBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.LR Ad3.LR.DTr Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2

theorem GlobalTheory.CompanionTheory.DInt2.norm_const (c d : Fin 2) (y : ℂ) : ‖2 * Real.pi * Complex.I * kap c d * y‖ ≤ 8 * ‖y‖ := by sorry
