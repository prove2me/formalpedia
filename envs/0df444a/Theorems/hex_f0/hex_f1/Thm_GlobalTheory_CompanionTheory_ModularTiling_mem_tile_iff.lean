-- Prove2me | Theorems.hex_f0.hex_f1.Thm_GlobalTheory_CompanionTheory_ModularTiling_mem_tile_iff
-- name    : GlobalTheory.CompanionTheory.ModularTiling.mem_tile_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:29.822307+00:00
-- url     : https://prove2.me/theorems/f0f1a6b3-ff63-5c51-a6ac-71c5ca29a1e6
-- title:
--   Modular Tiling: mem tile iff
-- statement:
--   The Modular Tiling construction uses the mem tile iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L72-L74

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularGroup CongruenceSubgroup Complex
open scoped MatrixGroups Modular Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModularTiling
attribute [local instance] countableSL
variable (Γ : Subgroup SL(2, ℤ))
variable {Γ}

theorem GlobalTheory.CompanionTheory.ModularTiling.mem_tile_iff {z : ℍ} :
    z ∈ tile Γ ↔ ∃ x : SL(2, ℤ) ⧸ Γ, (Quotient.out x : SL(2, ℤ)) • z ∈ 𝒟 := by sorry
