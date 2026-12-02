-- Prove2me | Theorems.hex_f2.hex_b1.Thm_SquareMaximality_Dual_abTwoForestCount_eq_adjugate_of_matrixTree
-- name    : SquareMaximality.Dual.abTwoForestCount_eq_adjugate_of_matrixTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:23:18.765876+00:00
-- url     : https://prove2.me/theorems/f2b10911-c695-50e3-8f97-d10337a27507
-- title:
--   Dual: ab Two Forest Count eq adjugate of matrix Tree
-- statement:
--   The diagonal all-minors identity for two distinct, previously
--   nonadjacent terminals follows from two ordinary Matrix--Tree cofactors: one
--   before and one after adjoining the terminal edge.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L541-L573
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L541-L573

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

theorem SquareMaximality.Dual.abTwoForestCount_eq_adjugate_of_matrixTree
    (hMatrixTree : LabeledMultigraphCofactorInput.{u, u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (a b : V) (hab : a ≠ b)
    (hnotadj : ¬G.Adj a b) :
    (abTwoForestCount G a b : ℝ) =
      (rayleighReducedLaplacian G b).adjugate ⟨a, hab⟩ ⟨a, hab⟩ := by sorry
