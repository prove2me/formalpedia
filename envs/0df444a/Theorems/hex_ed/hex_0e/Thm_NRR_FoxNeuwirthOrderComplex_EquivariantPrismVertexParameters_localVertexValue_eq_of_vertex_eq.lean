-- Prove2me | Theorems.hex_ed.hex_0e.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismVertexParameters_localVertexValue_eq_of_vertex_eq
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.localVertexValue_eq_of_vertex_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:55.863467+00:00
-- url     : https://prove2.me/theorems/ed0e8132-d53b-51ba-8b32-3c4c63cb4420
-- title:
--   Equivariant Prism Vertex Parameters: local Vertex Value eq of vertex eq
-- statement:
--   Shared geometric prism vertices receive identical local vector values.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L285-L293
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L285-L293

import Definitions.hex_31.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionPrismCharts
import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
set_option autoImplicit true
open NRR
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
open EquivariantCoordinateHomotopy
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.localVertexValue_eq_of_vertex_eq
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L)
    {q q' : PrismCell hp N L} {i i' : Fin (p + 1)}
    (h : SubdivisionPrismCharts.vertex hp N L q i =
      SubdivisionPrismCharts.vertex hp N L q' i') :
    localVertexValue hp N L a q i = localVertexValue hp N L a q' i' := by sorry
