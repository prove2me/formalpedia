-- Prove2me | Theorems.hex_fa.hex_45.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_diag_mul
-- name    : GlobalTheory.CompanionTheory.GodementFE.continuous_diag_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:33.441946+00:00
-- url     : https://prove2.me/theorems/fa455556-924d-58f8-b7a1-3ea2a6163b77
-- title:
--   Godement FE: continuous diag mul
-- statement:
--   The Godement FE construction uses the continuous diag mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AestronglyMeasurableWhittakerDiagUnits.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AestronglyMeasurableWhittakerDiagUnits.lean#L25-L29

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.continuous_diag_mul (g : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous fun a : ℂ => d2 a * g := by sorry
