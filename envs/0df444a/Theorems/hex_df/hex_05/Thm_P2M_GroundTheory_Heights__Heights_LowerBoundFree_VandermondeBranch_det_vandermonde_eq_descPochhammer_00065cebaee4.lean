-- Prove2me | Theorems.hex_df.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_det_vandermonde_eq_descPochhammer_00065cebaee4
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_det_vandermonde_eq_descPochhammer_00065cebaee4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:29.699415+00:00
-- url     : https://prove2.me/theorems/df052a37-3534-5520-9e5b-fd9e507f4491
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch det vandermonde eq desc Pochhammer 00065cebaee4: P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch det van
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch det vandermonde eq desc Pochhammer 00065cebaee4 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch det vandermonde eq desc Pochhammer 00065cebaee4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVandermondeBranch.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVandermondeBranch.lean#L9-L13

import Mathlib
import Definitions.hex_94.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVandermondeBranch
import Definitions.hex_01.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVandermondeBranch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open Polynomial Finset Equiv

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_det_vandermonde_eq_descPochhammer_00065cebaee4 {j : ℕ} (w : Fin j → ℚ) :
    (Matrix.vandermonde w).det =
      (Matrix.of (fun r s : Fin j => (descPochhammer ℚ (s : ℕ)).eval (w r))).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VandermondeBranch».«det_vandermonde_eq_descPochhammer» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_det_vandermonde_eq_descPochhammer_00065cebaee4
