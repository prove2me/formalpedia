-- Prove2me | Theorems.hex_f5.hex_25.Thm_GlobalTheory_SplitFlip_mem_innerVertices_flipPath
-- name    : GlobalTheory.SplitFlip.mem_innerVertices_flipPath
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T20:20:35.060723+00:00
-- url     : https://prove2.me/theorems/f52589a4-a1c1-44ea-bf7a-2dacbd113465
-- title:
--   Split Flip: mem inner Vertices flip Path
-- statement:
--   The Split Flip construction uses the mem inner Vertices flip Path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemGridPathInnerVerticesFlipGridPathAtSquare.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemGridPathInnerVerticesFlipGridPathAtSquare.lean#L32-L45

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_7c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemGridPathInnerVerticesFlipGridPathAtSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SplitFlip

theorem GlobalTheory.SplitFlip.mem_innerVertices_flipPath {γ : List Edge} {i j : ℕ} (hγ : IsPath γ) (hp : PassesThrough i j γ) :
    ∀ X ∈ innerVertices (flipPath i j γ), X ≠ (i, j) ∧ (X ≠ (i + 1, j + 1) → X ∈ innerVertices γ) := by sorry
