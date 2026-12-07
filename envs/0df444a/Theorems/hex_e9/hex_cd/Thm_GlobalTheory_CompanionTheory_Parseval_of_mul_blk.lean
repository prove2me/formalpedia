-- Prove2me | Theorems.hex_e9.hex_cd.Thm_GlobalTheory_CompanionTheory_Parseval_of_mul_blk
-- name    : GlobalTheory.CompanionTheory.Parseval.of_mul_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:04.748052+00:00
-- url     : https://prove2.me/theorems/e9cdff2b-e99b-5e6e-a757-c745ace1400e
-- title:
--   Parseval: of mul blk
-- statement:
--   The Parseval construction uses the of mul blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OfMulBlk.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OfMulBlk.lean#L13-L16

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_50.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfMulBlk
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval
open Ad3 Ad3.LR Ad3.LR.C

theorem GlobalTheory.CompanionTheory.Parseval.of_mul_blk (h : M22) (z : Fin 2 → ℝ) :
    Matrix.of.symm (Matrix.of h * blk z) = cat h (fun r => h r 0 * z 0 + h r 1 * z 1) := by sorry
