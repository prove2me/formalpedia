-- Prove2me | Theorems.hex_fc.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_mapDomain_weylAct_apply_431aabe41fd5
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_mapDomain_weylAct_apply_431aabe41fd5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:02:08.889249+00:00
-- url     : https://prove2.me/theorems/fc0b4e4d-fde4-5d3a-999c-9e74741d3844
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique map Domain weyl Act apply 431aabe41fd5: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique map Domain weyl Act
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique map Domain weyl Act apply 431aabe41fd5 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique map Domain weyl Act apply 431aabe41fd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L59-L61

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
omit [Fintype Ψ] [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_mapDomain_weylAct_apply_431aabe41fd5 (w : Ψ → Perm (Fin N)) (b : Ψ × Fin N →₀ ℕ) (τ : Ψ) (i : Fin N) :
    Finsupp.mapDomain (weylAct Ψ N w) b (τ, w τ i) = b (τ, i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«mapDomain_weylAct_apply» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_mapDomain_weylAct_apply_431aabe41fd5
