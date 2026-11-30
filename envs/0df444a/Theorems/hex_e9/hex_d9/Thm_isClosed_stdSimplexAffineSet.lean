-- Prove2me | Theorems.hex_e9.hex_d9.Thm_isClosed_stdSimplexAffineSet
-- name    : isClosed_stdSimplexAffineSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:40.765601+00:00
-- url     : https://prove2.me/theorems/e9d95fae-8f9e-4d21-b905-90ad667ee3c0
-- title:
--   is Closed std Simplex Affine Set: is Closed std Simplex Affine Set
-- statement:
--   `stdSimplexAffineSet` is closed over the reals.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L471-L480
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L471-L480

module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity

theorem isClosed_stdSimplexAffineSet :
    IsClosed (stdSimplexAffineSet (R := ℝ) (ι := ι)) := by sorry
