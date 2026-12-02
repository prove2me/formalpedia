-- Prove2me | Theorems.hex_e1.hex_75.Thm_Besicovitch_isCompact_closure_convexHull
-- name    : Besicovitch.isCompact_closure_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:04.378295+00:00
-- url     : https://prove2.me/theorems/e175971f-a8f6-5693-b9ae-a35f04a9cc64
-- title:
--   Besicovitch: is Compact closure convex Hull
-- statement:
--   The closed convex hull of a compact set is compact in a complete real normed space.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/CompactConvexHull.lean#L27-L29
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/CompactConvexHull.lean#L27-L29

module
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem Besicovitch.isCompact_closure_convexHull {s : Set E} (hs : IsCompact s) :
    IsCompact (closure (convexHull ℝ s)) := by sorry
