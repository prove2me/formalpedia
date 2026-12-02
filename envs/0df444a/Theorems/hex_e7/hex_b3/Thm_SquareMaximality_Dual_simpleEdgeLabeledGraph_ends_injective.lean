-- Prove2me | Theorems.hex_e7.hex_b3.Thm_SquareMaximality_Dual_simpleEdgeLabeledGraph_ends_injective
-- name    : SquareMaximality.Dual.simpleEdgeLabeledGraph_ends_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:23:04.198039+00:00
-- url     : https://prove2.me/theorems/e7b33b36-ca85-5cf5-9796-933f312e608a
-- title:
--   Dual: simple Edge Labeled Graph ends injective
-- statement:
--   The Dual construction uses the simple Edge Labeled Graph ends injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L48-L52
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L48-L52

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u

theorem SquareMaximality.Dual.simpleEdgeLabeledGraph_ends_injective
    {V : Type*} (G : SimpleGraph V) :
    Function.Injective (simpleEdgeLabeledGraph G).ends := by sorry
