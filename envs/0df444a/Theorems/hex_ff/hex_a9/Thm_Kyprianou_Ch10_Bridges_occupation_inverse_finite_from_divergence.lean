-- Prove2me | Theorems.hex_ff.hex_a9.Thm_Kyprianou_Ch10_Bridges_occupation_inverse_finite_from_divergence
-- name    : Kyprianou.Ch10.Bridges.occupation_inverse_finite_from_divergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:31:20.17683+00:00
-- url     : https://prove2.me/theorems/ffa99eae-597c-501c-8d62-4b9d4414f28e
-- title:
--   Divergent total occupation makes every finite inverse time finite
-- statement:
--   Exhaust the positive axis by integer horizons, find one horizon beyond the required occupation level, and bound the inverse by that horizon.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.occupation_inverse_finite_from_divergence
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω)
    (hD : (∫⁻ t in Ici (0 : ℝ), Y (Real.toNNReal t) w) = ⊤) (u : Time) :
    Clock.inverse (Clock.occupation Y w) (u : Mass) ≠ ⊤ := by sorry
