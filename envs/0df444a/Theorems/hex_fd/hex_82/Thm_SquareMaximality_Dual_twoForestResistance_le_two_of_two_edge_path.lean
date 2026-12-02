-- Prove2me | Theorems.hex_fd.hex_82.Thm_SquareMaximality_Dual_twoForestResistance_le_two_of_two_edge_path
-- name    : SquareMaximality.Dual.twoForestResistance_le_two_of_two_edge_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:15:09.886963+00:00
-- url     : https://prove2.me/theorems/fd82850e-e054-57c5-bbeb-910e27a1f50a
-- title:
--   Dual: two Forest Resistance le two of two edge path
-- statement:
--   A concrete two-edge path gives the sharp elementary resistance bound
--   `R(a,b) ≤ 2`, even when the ambient graph has unrelated components.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappRayleigh.lean#L49-L95
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappRayleigh.lean#L49-L95

import Definitions.hex_40.hex_3c.Def_SquareMaximality_Dual_TappWindowScan
import Definitions.hex_5b.hex_f0.Def_SquareMaximality_Dual_TappPrefixBounds
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section

theorem SquareMaximality.Dual.twoForestResistance_le_two_of_two_edge_path
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    {V : Type} [Fintype V] [DecidableEq V]
    (P : SimpleGraph V) [DecidableRel P.Adj]
    (a m b : V) (ham : P.Adj a m) (hmb : P.Adj m b)
    (hab : a ≠ b) (hnotadj : ¬P.Adj a b) :
    twoForestResistance P a b ≤ 2 := by sorry
