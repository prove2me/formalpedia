-- Prove2me | Theorems.hex_fe.hex_c8.Thm_GlobalTheory_Bergman_adjoint_sq_sq_le
-- name    : GlobalTheory.Bergman.adjoint_sq_sq_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:41:27.947364+00:00
-- url     : https://prove2.me/theorems/fec84058-c9d8-4a18-b6ba-466b9ffa4240
-- title:
--   Bergman: adjoint sq sq le
-- statement:
--   The Bergman construction uses the adjoint sq sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L58-L65

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem GlobalTheory.Bergman.adjoint_sq_sq_le [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] (l : V →ₗ[ℂ] E)
    {e : E} (he : ‖e‖ = 1) :
    ‖LinearMap.adjoint l e‖ ^ 2 ≤ ‖l (LinearMap.adjoint l e)‖ := by sorry
