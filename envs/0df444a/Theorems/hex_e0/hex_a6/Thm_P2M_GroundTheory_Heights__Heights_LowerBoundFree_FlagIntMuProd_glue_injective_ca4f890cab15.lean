-- Prove2me | Theorems.hex_e0.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_glue_injective_ca4f890cab15
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_glue_injective_ca4f890cab15
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:49:57.448808+00:00
-- url     : https://prove2.me/theorems/e0a6318e-6659-4e76-83bf-0940bcfbb5f6
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod glue injective ca4f890cab15: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod glue injective ca4f890cab15
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod glue injective ca4f890cab15 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod glue injective ca4f890cab15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L26-L31

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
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
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_glue_injective_ca4f890cab15 : Function.Injective (glue (Ψ := Ψ) (N := N)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«glue_injective» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_glue_injective_ca4f890cab15
