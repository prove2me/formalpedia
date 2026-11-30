-- Prove2me | Theorems.hex_df.hex_c5.Thm_QEC_Coding_BDL26QuantitativeBounds_subdivisionBoundaryEdge_card
-- name    : QEC.Coding.BDL26QuantitativeBounds.subdivisionBoundaryEdge_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T01:44:48.739318+00:00
-- url     : https://prove2.me/theorems/dfc5b598-98f0-4b6d-aeb6-054e301e352a
-- title:
--   BDL26 Quantitative Bounds: subdivision Boundary Edge card
-- statement:
--   The BDL26 Quantitative Bounds construction uses the subdivision Boundary Edge card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/QuantitativeBounds.lean#L281-L286
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/QuantitativeBounds.lean#L281-L286

import Definitions.hex_06.hex_fd.Def_QEC_Coding_FiniteAlternatingConstruction_DecodingGraph
import Mathlib.Algebra.Order.Floor.Semiring
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26QuantitativeBounds
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity BDL26RXLocalReplacement BDL26DecodingGraph

theorem QEC.Coding.BDL26QuantitativeBounds.subdivisionBoundaryEdge_card (P : TannerSquarePresentation) (x : P.X)
    (S : OddScale) :
    Fintype.card (SubdivisionBoundaryEdge P x S) =
      Fintype.card (XStarBoundaryEdge P x) * S.half := by sorry
