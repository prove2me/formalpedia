-- Prove2me | Theorems.hex_f2.hex_45.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_eq_bot_of_isArithVar_line_e0c780f27116
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_eq_bot_of_isArithVar_line_e0c780f27116
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:32:16.733808+00:00
-- url     : https://prove2.me/theorems/f245db68-d696-5dd3-a46f-57b026ed1bb5
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free eq bot of is Arith Var line e0c780f27116: P2 M Ground Theory Heights  Heights Lower Bound Free eq bot of is Arith Var line e0c780f27116
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free eq bot of is Arith Var line e0c780f27116 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free eq bot of is Arith Var line e0c780f27116 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineDim.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineDim.lean#L18-L37

import Mathlib
import Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
import Definitions.hex_48.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineDim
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped nonZeroDivisors

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_eq_bot_of_isArithVar_line_e0c780f27116 {W : Ideal (MRing (PBlk 2))} {d : ℕ} (hd : 1 ≤ d)
    (h : IsArithVar W (d + 1)) : W = ⊥ ∧ d = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«eq_bot_of_isArithVar_line» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_eq_bot_of_isArithVar_line_e0c780f27116
