-- Prove2me | Theorems.hex_ec.hex_2e.Thm_GlobalTheory_CompanionTheory_WhIwasawa_continuous_and_iwasawa_bound
-- name    : GlobalTheory.CompanionTheory.WhIwasawa.continuous_and_iwasawa_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:57:09.103041+00:00
-- url     : https://prove2.me/theorems/ec2e6a51-2e87-50f9-8db3-c144541b2054
-- title:
--   Wh Iwasawa: continuous and iwasawa bound
-- statement:
--   The Wh Iwasawa construction uses the continuous and iwasawa bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerVectorGaugeBound.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerVectorGaugeBound.lean#L11-L39

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Definitions.hex_0d.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableGodementJacquetDual
import Definitions.hex_84.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerVectorGaugeBound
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhIwasawa

theorem GlobalTheory.CompanionTheory.WhIwasawa.continuous_and_iwasawa_bound : ForT fun F _ _ _ _ _ _ ψ ω G V' => ∀ W ∈ V', Continuous W ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ h : GL (Fin 2) F,
  ‖W h‖ ≤ C * ((modulus (h.val).det : ℝ) / mx (e2r h) ^ 2) ^ (1 / 2 - ε) := by sorry
