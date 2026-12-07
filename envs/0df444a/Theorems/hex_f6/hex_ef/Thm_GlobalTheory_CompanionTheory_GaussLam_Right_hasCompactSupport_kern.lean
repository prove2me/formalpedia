-- Prove2me | Theorems.hex_f6.hex_ef.Thm_GlobalTheory_CompanionTheory_GaussLam_Right_hasCompactSupport_kern
-- name    : GlobalTheory.CompanionTheory.GaussLam.Right.hasCompactSupport_kern
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:42.94348+00:00
-- url     : https://prove2.me/theorems/f6ef25f4-8dba-560c-935e-7f5525a1d597
-- title:
--   Right: has Compact Support kern
-- statement:
--   The Right construction uses the has Compact Support kern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantNormOne.lean#L129-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantNormOne.lean#L129-L136

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_23.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
open Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.Right
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.GaussLam.Right.hasCompactSupport_kern {χ : AddChar F Circle} {Φ : E → ℂ} (hΦ : HasCompactSupport Φ)
    {g : F → ℂ} (hg : HasCompactSupport g) : HasCompactSupport (kern E χ g Φ) := by sorry
