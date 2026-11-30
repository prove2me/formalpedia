-- Prove2me | Theorems.hex_ef.hex_81.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_bounds_6cb5c00e8008
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_bounds_6cb5c00e8008
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:02:25.849281+00:00
-- url     : https://prove2.me/theorems/ef81d403-4926-56be-85f6-1919978072bc
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique bounds 6cb5c00e8008: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique bounds 6cb5c00e8008
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique bounds 6cb5c00e8008 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique bounds 6cb5c00e8008 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L108-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L108-L167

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_bounds_6cb5c00e8008 (hj : j ≤ N) (b : Ψ × Fin N →₀ ℕ)
    (hinj : ∀ τ (i k : Fin N), ((i : ℕ) < j ↔ (k : ℕ) < j) → b (τ, i) = b (τ, k) → i = k)
    (hdeg : b.degree = (rhoBlock Ψ N j).degree) (τ : Ψ) (i : Fin N) :
    b (τ, i) < if (i : ℕ) < j then j else N - j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«bounds» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_bounds_6cb5c00e8008
