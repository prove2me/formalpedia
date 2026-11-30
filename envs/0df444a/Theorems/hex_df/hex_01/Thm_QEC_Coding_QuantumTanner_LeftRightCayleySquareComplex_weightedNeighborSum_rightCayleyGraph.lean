-- Prove2me | Theorems.hex_df.hex_01.Thm_QEC_Coding_QuantumTanner_LeftRightCayleySquareComplex_weightedNeighborSum_rightCayleyGraph
-- name    : QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex.weightedNeighborSum_rightCayleyGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T00:55:43.600261+00:00
-- url     : https://prove2.me/theorems/df014568-8684-43f7-9ba4-ce31fd8e6fdf
-- title:
--   Left Right Cayley Square Complex: weighted Neighbor Sum right Cayley Graph
-- statement:
--   The Left Right Cayley Square Complex construction uses the weighted Neighbor Sum right Cayley Graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuantumTanner/CayleySquareGraph.lean#L150-L158
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuantumTanner/CayleySquareGraph.lean#L150-L158

import Definitions.hex_b6.hex_70.Def_QEC_Coding_QuantumTanner_SquareGraph
import Definitions.hex_1f.hex_a2.Def_QEC_Coding_QuantumTanner_CayleyLink
import Definitions.hex_06.hex_07.Def_QEC_Coding_QuantumTanner_HeavyEdges
import Definitions.hex_2c.hex_f3.Def_QEC_Coding_ExpanderCodes_SmallSetExpansionOperators
import Definitions.hex_86.hex_8c.Def_QEC_Coding_QuantumTanner_CayleySquareGraph
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.QuantumTanner QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex
open Classical QEC.Coding.SmallSetExpansion
universe v
variable {G A B Square : Type v} [Group G] [Fintype G] [Fintype A] [Fintype B]
  [Fintype Square]

theorem QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex.weightedNeighborSum_rightCayleyGraph
    (X : LeftRightCayleySquareComplex G A B Square) (f : G → ℝ) (g : G) :
    weightedNeighborSum X.rightCayleyGraph f g = ∑ b, f (g * X.rightGenerator b) := by sorry
