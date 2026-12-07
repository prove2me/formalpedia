-- Prove2me | Theorems.hex_f2.hex_ae.Thm_GlobalTheory_CompanionTheory_PureTensor_mul_mem_pureSpan
-- name    : GlobalTheory.CompanionTheory.PureTensor.mul_mem_pureSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:18.236816+00:00
-- url     : https://prove2.me/theorems/f2ae1f52-1330-5838-b005-931f2fef61cb
-- title:
--   Pure Tensor: mul mem pure Span
-- statement:
--   The Pure Tensor construction uses the mul mem pure Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureTensorDecompositionLocal.lean#L37-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureTensorDecompositionLocal.lean#L37-L57

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTensor

theorem GlobalTheory.CompanionTheory.PureTensor.mul_mem_pureSpan {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a : X → ℂ}
    {b : Y → ℂ} (ha : LCC a) (hb : LCC b) {h : X × Y → ℂ} (hh : h ∈ pureSpan X Y) :
    (fun p => h p * (a p.1 * b p.2)) ∈ pureSpan X Y := by sorry
