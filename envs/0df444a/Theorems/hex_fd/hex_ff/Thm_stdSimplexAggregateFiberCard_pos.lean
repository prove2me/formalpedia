-- Prove2me | Theorems.hex_fd.hex_ff.Thm_stdSimplexAggregateFiberCard_pos
-- name    : stdSimplexAggregateFiberCard_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:21.370114+00:00
-- url     : https://prove2.me/theorems/fdffb987-44f1-4dd0-b377-e6992a63c60d
-- title:
--   std Simplex Aggregate Fiber Card pos: std Simplex Aggregate Fiber Card pos
-- statement:
--   Every fiber of a surjective aggregation map has positive cardinality.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L93-L99
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L93-L99

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Data.Fintype.BigOperators
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
open scoped Classical
open Convexity

theorem stdSimplexAggregateFiberCard_pos {κ : Type*} {f : ι → κ}
    (hf : Function.Surjective f) (k : κ) :
    0 < stdSimplexAggregateFiberCard f k := by sorry
