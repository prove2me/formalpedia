-- Prove2me | Theorems.hex_f2.hex_3b.Thm_GlobalTheory_CompanionTheory_GJTwo_PhkS_div_mem_valBall
-- name    : GlobalTheory.CompanionTheory.GJTwo.PhkS.div_mem_valBall
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:47.295585+00:00
-- url     : https://prove2.me/theorems/f23b649f-9c0d-548d-8e2a-3196f14b047e
-- title:
--   Phk S: div mem val Ball
-- statement:
--   The Phk S construction uses the div mem val Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L89-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L89-L109

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelBoundedCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.PhkS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GJTwo.PhkS.div_mem_valBall {c ξ : F} {n : ℤ}
    (h : ((modulus c * (residueCard F : NNReal) ^ n : NNReal) : ℝ) < modulus ξ) :
    ξ ≠ 0 ∧ c / ξ ∈ valBall F n := by sorry
