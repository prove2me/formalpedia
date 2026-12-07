-- Prove2me | Theorems.hex_ee.hex_23.Thm_GlobalTheory_CompanionTheory_ModulusWeight_integrable_modulus_rpow_indicator
-- name    : GlobalTheory.CompanionTheory.ModulusWeight.integrable_modulus_rpow_indicator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:30.776595+00:00
-- url     : https://prove2.me/theorems/ee237816-7887-5ae8-a708-60bebe694af9
-- title:
--   Modulus Weight: integrable modulus rpow indicator
-- statement:
--   The Modulus Weight construction uses the integrable modulus rpow indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableModulusPowOnBoundedUnits.lean#L14-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableModulusPowOnBoundedUnits.lean#L14-L53

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_d8.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricSumBelowThreshold
import Definitions.hex_15.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableModulusPowOnBoundedUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModulusWeight

theorem GlobalTheory.CompanionTheory.ModulusWeight.integrable_modulus_rpow_indicator : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (δ B : ℝ), 0 < δ → Integrable (fun a : Fˣ => Set.indicator {a : Fˣ | (modulus (a : F) : ℝ) ≤ B} (fun a : Fˣ => (modulus (a : F) : ℝ) ^ δ) a) (multHaar F) := by sorry
