-- Prove2me | Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
-- name    : preimage_stdSimplexCoordMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:02:35.737403+00:00
-- url     : https://prove2.me/theorems/f477c31c-cf43-4d83-b597-c2d4abbea963
-- title:
--   preimage std Simplex Coord Map: preimage std Simplex Coord Map
-- statement:
--   The preimage of the coordinate realization of the standard simplex under
--   `stdSimplexCoordMap i` is `stdSimplexFreeCoords i`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L51-L73
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L51-L73

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
variable [CommRing R] [PartialOrder R] [IsOrderedRing R]

theorem preimage_stdSimplexCoordMap (i : ι) :
    stdSimplexCoordMap i ⁻¹' Convexity.StdSimplex.coordinateSet R ι = stdSimplexFreeCoords i := by sorry
