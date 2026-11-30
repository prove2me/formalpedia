-- Prove2me | Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
-- name    : Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:37:20.609527+00:00
-- url     : https://prove2.me/theorems/fc6b37c0-2811-4e53-bce2-a2e35d8904a4
-- title:
--   Std Simplex: weights map eq std Simplex Aggregate
-- statement:
--   Mapping an intrinsic standard-simplex point and then reading its weights agrees with
--   aggregation of its finite coordinate function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L58-L65
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L58-L65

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
open Convexity Convexity.StdSimplex
variable {κ R : Type*} [Fintype κ]
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

theorem Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate (f : ι → κ) (s : StdSimplex R ι) :
    (fun k ↦ (s.map f).weights k) =
      stdSimplexAggregate f (fun i ↦ s.weights i) := by sorry
