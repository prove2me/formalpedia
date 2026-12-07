-- Prove2me | Theorems.hex_fe.hex_6e.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_godement
-- name    : GlobalTheory.CompanionTheory.GodementFE.continuous_godement
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:35.306583+00:00
-- url     : https://prove2.me/theorems/fe6e8d01-3d0d-57b3-afd2-5435899ef5db
-- title:
--   Godement FE: continuous godement
-- statement:
--   The Godement FE construction uses the continuous godement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AestronglyMeasurableWhittakerDiagUnits.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AestronglyMeasurableWhittakerDiagUnits.lean#L31-L37

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul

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

theorem GlobalTheory.CompanionTheory.GodementFE.continuous_godement (f : SchwartzMap (Fin 2 → ℂ) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous fun p : (ℂ × ℂ) × ℂ =>
      f (Matrix.vecMul ![p.1.2, p.1.2 * p.2] (d2 p.1.1 * g)) * psiC (-p.2) := by sorry
