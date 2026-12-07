-- Prove2me | Theorems.hex_ee.hex_97.Thm_GlobalTheory_CompanionTheory_RSFT_coe_absNormUnits_primeIdealUnit
-- name    : GlobalTheory.CompanionTheory.RSFT.coe_absNormUnits_primeIdealUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:44.683038+00:00
-- url     : https://prove2.me/theorems/ee97e21d-2f58-5306-a7b9-b8fb4ad4a15b
-- title:
--   RSFT: coe abs Norm Units prime Ideal Unit
-- statement:
--   The RSFT construction uses the coe abs Norm Units prime Ideal Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeAbsNormUnitsPrimeIdealUnit.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeAbsNormUnitsPrimeIdealUnit.lean#L25-L28

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_f5.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeAbsNormUnitsPrimeIdealUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 vecAt awayIntegral awayBox)
open GroundTheory.Automorphic.GJMatrix (cosetInd localTensor localFourierPi localMeasurePi)
open Ad3 Ad3.R
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap nonZeroDivisors Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSFT

theorem GlobalTheory.CompanionTheory.RSFT.coe_absNormUnits_primeIdealUnit (w : Pl) :
    ((absNormUnits (primeIdealUnit w) : ℝˣ) : ℝ) = (pOf w : ℝ) := by sorry
