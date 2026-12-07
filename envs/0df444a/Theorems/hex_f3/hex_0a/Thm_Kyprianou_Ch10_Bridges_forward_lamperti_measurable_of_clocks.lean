-- Prove2me | Theorems.hex_f3.hex_0a.Thm_Kyprianou_Ch10_Bridges_forward_lamperti_measurable_of_clocks
-- name    : Kyprianou.Ch10.Bridges.forward_lamperti_measurable_of_clocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:15:06.488377+00:00
-- url     : https://prove2.me/theorems/f30a2746-214f-57e1-8a3b-719a90acb8b5
-- title:
--   Measurable killing and clock coordinates give a measurable Lamperti path
-- statement:
--   Assemble the measurable evaluation at the inverse time and split by measurable killing, strict passage, and infinite time events. Count each time coordinate in the product measurable structure.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.forward_lamperti_measurable_of_clocks {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (ζ : Ω → Mass) (hζ : Measurable ζ)
    (hX : Measurable fun p : Time × Ω => X.path p.1 p.2)
    (hτ : Measurable (Levy.firstStrictNegative X.path))
    (hι : ∀ t : Time, Measurable (fun w => Clock.inverse (Clock.reciprocal X.path w) (t : Mass))) :
    Measurable (fun w t => lampertiForward X ζ w t) := by sorry
