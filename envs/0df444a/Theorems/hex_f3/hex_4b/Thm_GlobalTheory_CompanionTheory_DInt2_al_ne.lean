-- Prove2me | Theorems.hex_f3.hex_4b.Thm_GlobalTheory_CompanionTheory_DInt2_al_ne
-- name    : GlobalTheory.CompanionTheory.DInt2.al_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:33:28.368557+00:00
-- url     : https://prove2.me/theorems/f34b1a4b-6c81-5e9e-b4c0-6096aed125a1
-- title:
--   DInt2: al ne
-- statement:
--   The DInt2 construction uses the al ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondWeightIntegralBound.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondWeightIntegralBound.lean#L81-L82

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
import Theorems.hex_6b.hex_cc.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_al_ne
import Theorems.hex_54.hex_af.Thm_GlobalTheory_CompanionTheory_DInt2_WMaj_al_ne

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

theorem GlobalTheory.CompanionTheory.DInt2.al_ne (h : M22) (hd : 0 < (Matrix.of h).det) : al h ≠ 0 := by sorry
