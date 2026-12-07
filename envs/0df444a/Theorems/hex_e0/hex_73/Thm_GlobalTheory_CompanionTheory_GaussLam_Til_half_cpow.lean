-- Prove2me | Theorems.hex_e0.hex_73.Thm_GlobalTheory_CompanionTheory_GaussLam_Til_half_cpow
-- name    : GlobalTheory.CompanionTheory.GaussLam.Til.half_cpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:43.04156+00:00
-- url     : https://prove2.me/theorems/e0733253-b050-5eb4-9719-e440201983b7
-- title:
--   Til: half cpow
-- statement:
--   The Til construction uses the half cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticCharacterNormGroup.lean#L103-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticCharacterNormGroup.lean#L103-L112

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_67.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticCharacterNormGroup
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.Til
open Topology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (E : Type) [CommRing E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.GaussLam.Til.half_cpow {m : ℝ} (hm : 0 < m) :
    ∃ w : ℂ, w ≠ 0 ∧ ((m : ℂ)) ^ (1 / 2 : ℂ) = w ∧ ((m⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = w⁻¹ ∧
      (m : ℂ) = w * w := by sorry
