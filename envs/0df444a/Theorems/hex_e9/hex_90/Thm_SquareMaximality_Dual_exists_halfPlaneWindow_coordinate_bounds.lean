-- Prove2me | Theorems.hex_e9.hex_90.Thm_SquareMaximality_Dual_exists_halfPlaneWindow_coordinate_bounds
-- name    : SquareMaximality.Dual.exists_halfPlaneWindow_coordinate_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:23:35.527703+00:00
-- url     : https://prove2.me/theorems/e990b785-8b46-5e0c-b4b3-6499dceaf33c
-- title:
--   Dual: exists half Plane Window coordinate bounds
-- statement:
--   Every finite coordinate embedding admits box bounds large enough for
--   the canonical exhaustion comparison.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1394-L1415
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1394-L1415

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

theorem SquareMaximality.Dual.exists_halfPlaneWindow_coordinate_bounds
    {V : Type} [Fintype V] (coord : V ↪ Boundary.LatticePoint)
    (z : Boundary.LatticePoint) :
    ∃ X Y,
      z.1 + 1 < X ∧ z.2 + 1 < Y ∧
      (∀ v, (coord v).1 < X) ∧ ∀ v, (coord v).2 < Y := by sorry
