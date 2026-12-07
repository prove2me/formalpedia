-- Prove2me | Theorems.hex_ff.hex_a9.Thm_GlobalTheory_T_lintegral_bounded_modulus_power_finite
-- name    : GlobalTheory.T.lintegral_bounded_modulus_power_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:23.069225+00:00
-- url     : https://prove2.me/theorems/ffa90f15-9d1b-515b-b03d-16934319e947
-- title:
--   T: lintegral bounded modulus power finite
-- statement:
--   The T construction uses the lintegral bounded modulus power finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralBoundedModulusPowerFiniteStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralBoundedModulusPowerFiniteStatement.lean#L10-L12

import Mathlib
import Definitions.hex_c2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedModulusPowerFinite
import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_61.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedModulusPowerFiniteStatement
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

theorem GlobalTheory.T.lintegral_bounded_modulus_power_finite : ForS fun F _ _ _ _ _ _ _ => ∀ B e : ℝ, 0 < e →
  ∫⁻ a : Fˣ, Set.indicator {a : Fˣ | (modulus (a : F) : ℝ) ≤ B} (fun a => ENNReal.ofReal ((modulus (a : F) : ℝ) ^ e)) a ∂multHaar F < ⊤ := by sorry
