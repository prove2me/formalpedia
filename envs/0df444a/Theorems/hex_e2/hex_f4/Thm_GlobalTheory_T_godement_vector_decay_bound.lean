-- Prove2me | Theorems.hex_e2.hex_f4.Thm_GlobalTheory_T_godement_vector_decay_bound
-- name    : GlobalTheory.T.godement_vector_decay_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:39:05.125184+00:00
-- url     : https://prove2.me/theorems/e2f4d4bf-baa7-51d7-b6b4-f732329ce4a2
-- title:
--   T: godement vector decay bound
-- statement:
--   The T construction uses the godement vector decay bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementVectorDecayBoundStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementVectorDecayBoundStatement.lean#L10-L14

import Mathlib
import Definitions.hex_4f.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementVectorDecayBound
import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_b8.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementVectorDecayBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.godement_vector_decay_bound : ForS fun F _ _ _ _ _ _ ψ => ∀ ν : Fˣ →* ℂˣ, IsUnit1 ν → ∀ W₀ ∈ V2 ψ ν ν⁻¹,
  (∀ x g, W₀ (uni2 x * g) = (ψ x : ℂ) * W₀ g) ∧ (∀ (a : Fˣ) g, W₀ (dg2 a a * g) = W₀ g) ∧ Continuous W₀ ∧
  ∀ ε : ℝ, 0 < ε → ∃ C B : ℝ, 0 ≤ C ∧ ∀ (a : Fˣ), ∀ k ∈ GLnLocal.integralGL F 2,
    ‖W₀ (dg2 a 1 * k)‖ ≤ C * (modulus (a : F) : ℝ) ^ (1 / 2 - ε) ∧ (W₀ (dg2 a 1 * k) ≠ 0 → (modulus (a : F) : ℝ) ≤ B) := by sorry
