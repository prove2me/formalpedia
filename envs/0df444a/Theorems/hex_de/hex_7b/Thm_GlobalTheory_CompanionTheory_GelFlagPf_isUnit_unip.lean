-- Prove2me | Theorems.hex_de.hex_7b.Thm_GlobalTheory_CompanionTheory_GelFlagPf_isUnit_unip
-- name    : GlobalTheory.CompanionTheory.GelFlagPf.isUnit_unip
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:55:14.867937+00:00
-- url     : https://prove2.me/theorems/de7b83e2-26ce-59d4-a598-2e9a9a721485
-- title:
--   Gel Flag Pf: is Unit unip
-- statement:
--   The Gel Flag Pf construction uses the is Unit unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffMulRight.lean#L139-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffMulRight.lean#L139-L155

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_30.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommuteStatement
import Definitions.hex_8b.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormalStatement
import Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelFlagPf
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.GelFlagPf.isUnit_unip {blk : Fin n → ℕ} (hb : ∀ a, blk a ≤ 2) {u : Mat n}
    (hu : ∀ a b, ¬ blk a < blk b → (u - 1) a b = 0) : IsUnit u := by sorry
