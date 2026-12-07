-- Prove2me | Theorems.hex_ee.hex_2b.Thm_P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_zero__c5de27c58a08
-- name    : P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_zero__c5de27c58a08
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:51.52437+00:00
-- url     : https://prove2.me/theorems/ee2bd56e-7223-5f6b-8263-4992bc95babf
-- title:
--   P2 M Global Theory Companion Theory Real Weil r WR zero  c5de27c58a08: P2 M Global Theory Companion Theory Real Weil r WR zero  c5de27c58a08
-- statement:
--   The P2 M Global Theory Companion Theory Real Weil r WR zero  c5de27c58a08 construction uses the P2 M Global Theory Companion Theory Real Weil r WR zero  c5de27c58a08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L407-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilRepresentationHypothesis.lean#L407-L409

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Ad3.K Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealWeil
open Filter Topology
open scoped FourierTransform

theorem P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_zero__c5de27c58a08 {a : ℝ} (ha : a ≠ 0) (b d : ℝ) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR a b 0 d Φ z = ee (a * b * Complex.normSq z) * (a : ℂ) * Φ ((a : ℂ) * z) := by sorry

alias «GlobalTheory».«CompanionTheory».«RealWeil».«rWR_zero'» := P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_zero__c5de27c58a08
