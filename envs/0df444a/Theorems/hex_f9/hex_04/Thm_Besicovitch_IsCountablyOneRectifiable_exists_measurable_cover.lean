-- Prove2me | Theorems.hex_f9.hex_04.Thm_Besicovitch_IsCountablyOneRectifiable_exists_measurable_cover
-- name    : Besicovitch.IsCountablyOneRectifiable.exists_measurable_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:11.512659+00:00
-- url     : https://prove2.me/theorems/f9046f77-7eac-5f31-81f0-31126cd10785
-- title:
--   Is Countably One Rectifiable: exists measurable cover
-- statement:
--   A rectifiable set is covered up to a null set by a measurable rectifiable set.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Decomposition.lean#L46-L51
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Decomposition.lean#L46-L51

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Order.IsLUB
public import Definitions.hex_c9.hex_cf.Def_Besicovitch_Rectifiability_Decomposition
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.IsCountablyOneRectifiable.exists_measurable_cover {s : Set X}
    (hs : IsCountablyOneRectifiable s) :
    ∃ t : Set X, MeasurableSet t ∧ IsCountablyOneRectifiable t ∧ μH[1] (s \ t) = 0 := by sorry
