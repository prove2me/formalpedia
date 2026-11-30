-- Prove2me | Theorems.hex_df.hex_43.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_smul_7009ef8724d1
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_smul_7009ef8724d1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:04.190581+00:00
-- url     : https://prove2.me/theorems/df43d813-0fc1-59b5-b8e1-2ef76556c45f
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int smul 7009ef8724d1: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int smul 7009ef8724d1
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int smul 7009ef8724d1 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod flag Int smul 7009ef8724d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProd.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProd.lean#L45-L50

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
import Definitions.hex_c1.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProd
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
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_smul_7009ef8724d1 (c : ℚ) (P : RootPoly Ψ N) : flagInt Ψ N (c • P) = c * flagInt Ψ N P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«flagInt_smul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_smul_7009ef8724d1
