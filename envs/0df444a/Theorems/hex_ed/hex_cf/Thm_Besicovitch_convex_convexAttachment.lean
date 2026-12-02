-- Prove2me | Theorems.hex_ed.hex_cf.Thm_Besicovitch_convex_convexAttachment
-- name    : Besicovitch.convex_convexAttachment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:33.688473+00:00
-- url     : https://prove2.me/theorems/edcf5895-1a1e-5dfb-9512-26878d96bcfe
-- title:
--   Besicovitch: convex convex Attachment
-- statement:
--   The Besicovitch construction uses the convex convex Attachment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L38-L40
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L38-L40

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

theorem Besicovitch.convex_convexAttachment (F V : Set E) :
    Convex ℝ (convexAttachment F V) := by sorry
