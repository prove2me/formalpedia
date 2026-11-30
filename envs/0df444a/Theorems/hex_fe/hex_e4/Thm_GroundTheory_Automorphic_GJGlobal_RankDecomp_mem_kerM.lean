-- Prove2me | Theorems.hex_fe.hex_e4.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_mem_kerM
-- name    : GroundTheory.Automorphic.GJGlobal.RankDecomp.mem_kerM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:07.299358+00:00
-- url     : https://prove2.me/theorems/fee446fd-d540-451c-ba3e-a0b983079815
-- title:
--   Rank Decomp: mem ker M
-- statement:
--   The Rank Decomp construction uses the mem ker M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L99-L100

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function Module
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open GroundTheory.Automorphic.GJGlobal.RankDecomp
variable {K : Type*} [Field K] {n : ℕ} (k : ℕ)
variable {k}

theorem GroundTheory.Automorphic.GJGlobal.RankDecomp.mem_kerM {Z : Matrix (Fin n) (Fin n) K} {v : Fin n → K} : v ∈ kerM Z ↔ Z.mulVec v = 0 := by sorry
