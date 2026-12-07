-- Prove2me | Theorems.hex_ec.hex_bb.Thm_GlobalTheory_CompanionTheory_GaussLam_Til_mem_of_gTil_ne_zero
-- name    : GlobalTheory.CompanionTheory.GaussLam.Til.mem_of_gTil_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:59.838658+00:00
-- url     : https://prove2.me/theorems/ecbbb915-4526-5784-84cd-c899ff77b33e
-- title:
--   Til: mem of g Til ne zero
-- statement:
--   The Til construction uses the mem of g Til ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticCharacterNormGroup.lean#L46-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticCharacterNormGroup.lean#L46-L62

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

theorem GlobalTheory.CompanionTheory.GaussLam.Til.mem_of_gTil_ne_zero {g : F → ℂ} {N M : ℤ} (hN : ∀ h ∈ valBall F N, g h = 0)
    (hM : ∀ x, g x ≠ 0 → x ∈ valBall F M) {y : F} (hy : gTil E g y ≠ 0) :
    y ∈ valBall F (-N) ∧ y ∉ valBall F (1 - M) := by sorry
