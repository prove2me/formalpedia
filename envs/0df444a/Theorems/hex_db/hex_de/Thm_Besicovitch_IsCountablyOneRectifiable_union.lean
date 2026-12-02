-- Prove2me | Theorems.hex_db.hex_de.Thm_Besicovitch_IsCountablyOneRectifiable_union
-- name    : Besicovitch.IsCountablyOneRectifiable.union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:55.791985+00:00
-- url     : https://prove2.me/theorems/dbdea796-01ba-597c-bddc-12f91ce9a8bd
-- title:
--   Is Countably One Rectifiable: union
-- statement:
--   The union of two countably one-rectifiable sets is countably one-rectifiable.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L73-L88
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L73-L88

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Data.Nat.Pairing
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped MeasureTheory NNReal
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.IsCountablyOneRectifiable.union {s t : Set X} (hs : IsCountablyOneRectifiable s)
    (ht : IsCountablyOneRectifiable t) : IsCountablyOneRectifiable (s ∪ t) := by sorry
