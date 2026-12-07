-- Prove2me | Theorems.hex_e7.hex_7c.Thm_Kyprianou_Ch10_Exercise102Repair_levy_density_measurable_natural_past
-- name    : Kyprianou.Ch10.Exercise102Repair.levy_density_measurable_natural_past
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:10:00.865729+00:00
-- url     : https://prove2.me/theorems/e77cef47-6639-5d3e-a478-16f028bc71d2
-- title:
--   The Lévy conditioning density is measurable in the natural past
-- statement:
--   Clean history gives the same positive state as strict survival. In particular the density vanishes at a zero contact, so strict cutoff creates no future dependence.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)

theorem Kyprianou.Ch10.Exercise102Repair.levy_density_measurable_natural_past {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (ht : 0 < t) :
    Measurable[levyNaturalPast X t] (levyDensity X x t) := by sorry
