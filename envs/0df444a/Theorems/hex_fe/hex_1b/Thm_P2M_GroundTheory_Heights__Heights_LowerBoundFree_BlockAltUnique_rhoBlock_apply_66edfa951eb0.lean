-- Prove2me | Theorems.hex_fe.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_apply_66edfa951eb0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_apply_66edfa951eb0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:02:04.109027+00:00
-- url     : https://prove2.me/theorems/fe1bc076-ad92-52a8-a29e-3963a8d8dc59
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique rho Block apply 66edfa951eb0: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique rho Block apply 66edfa951eb0
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique rho Block apply 66edfa951eb0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique rho Block apply 66edfa951eb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L64-L66

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_apply_66edfa951eb0 (τ : Ψ) (i : Fin N) :
    rhoBlock Ψ N j (τ, i) = if (i : ℕ) < j then j - 1 - (i : ℕ) else N - 1 - (i : ℕ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«rhoBlock_apply» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_apply_66edfa951eb0
