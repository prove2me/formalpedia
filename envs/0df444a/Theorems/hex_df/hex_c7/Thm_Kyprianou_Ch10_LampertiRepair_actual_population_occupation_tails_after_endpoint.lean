-- Prove2me | Theorems.hex_df.hex_c7.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_occupation_tails_after_endpoint
-- name    : Kyprianou.Ch10.LampertiRepair.actual_population_occupation_tails_after_endpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:11:05.21334+00:00
-- url     : https://prove2.me/theorems/dfc7c79d-8ab5-5509-894d-28f2556620e0
-- title:
--   Absorption at zero makes occupation flat, and absorption at infinity makes it immediately infinite
-- statement:
--   Split the Lebesgue integral at the actual endpoint. The remaining interval integrates zero after extinction or infinity after explosion whenever it has positive length.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_population_occupation_tails_after_endpoint
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hAbs : ∀ t ≥ b, Y t w = Y b w) :
    let A := Clock.occupation Y w
    (Y b w = 0 → ∀ t ≥ b, A t = A b) ∧
      (Y b w = ⊤ → ∀ t > b, A t = ⊤) := by sorry
