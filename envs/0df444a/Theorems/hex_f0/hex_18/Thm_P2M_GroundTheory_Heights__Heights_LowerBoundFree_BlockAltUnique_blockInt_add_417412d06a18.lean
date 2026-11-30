-- Prove2me | Theorems.hex_f0.hex_18.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockInt_add_417412d06a18
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockInt_add_417412d06a18
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:41.511524+00:00
-- url     : https://prove2.me/theorems/f018e241-0267-5110-8589-c2179774498b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Int add 417412d06a18: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Int add 417412d06a18
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Int add 417412d06a18 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique block Int add 417412d06a18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L255-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L255-L257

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockInt_add_417412d06a18 (P Q : RootPoly Ψ N) :
    blockInt Ψ N j (P + Q) = blockInt Ψ N j P + blockInt Ψ N j Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«blockInt_add» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockInt_add_417412d06a18
