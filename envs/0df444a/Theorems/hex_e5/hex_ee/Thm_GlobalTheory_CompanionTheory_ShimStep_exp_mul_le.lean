-- Prove2me | Theorems.hex_e5.hex_ee.Thm_GlobalTheory_CompanionTheory_ShimStep_exp_mul_le
-- name    : GlobalTheory.CompanionTheory.ShimStep.exp_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:34.825247+00:00
-- url     : https://prove2.me/theorems/e5eed5f2-dd13-57c8-8b10-19b32cb37e92
-- title:
--   Shim Step: exp mul le
-- statement:
--   The Shim Step construction uses the exp mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L13-L25

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShimStep

theorem GlobalTheory.CompanionTheory.ShimStep.exp_mul_le {C₁ C₂ u : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hu : 0 ≤ u) :
    (C₁ * Real.exp (C₁ * u)) * (C₂ * Real.exp (C₂ * u)) ≤
      (C₁ * C₂ + C₁ + C₂) * Real.exp ((C₁ * C₂ + C₁ + C₂) * u) := by sorry
