-- Prove2me | Theorems.hex_e6.hex_c4.Thm_Besicovitch_inter_subset_convexAttachment
-- name    : Besicovitch.inter_subset_convexAttachment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:33.393996+00:00
-- url     : https://prove2.me/theorems/e6c4ff0b-6876-59ec-9dbb-2fdedef668b8
-- title:
--   Besicovitch: inter subset convex Attachment
-- statement:
--   Every core point already in a hole belongs to its attachment.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L49-L55
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L49-L55

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.TotallyBounded
public import Definitions.hex_2b.hex_7a.Def_Besicovitch_Rectifiability_ConvexAttachment
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Besicovitch.inter_subset_convexAttachment {F V : Set E}
    (hdiam : 0 < Metric.diam V) :
    F ∩ V ⊆ convexAttachment F V := by sorry
