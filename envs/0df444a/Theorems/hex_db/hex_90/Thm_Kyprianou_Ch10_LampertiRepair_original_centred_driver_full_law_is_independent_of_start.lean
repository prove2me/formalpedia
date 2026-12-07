-- Prove2me | Theorems.hex_db.hex_90.Thm_Kyprianou_Ch10_LampertiRepair_original_centred_driver_full_law_is_independent_of_start
-- name    : Kyprianou.Ch10.LampertiRepair.original_centred_driver_full_law_is_independent_of_start
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:29:11.563872+00:00
-- url     : https://prove2.me/theorems/db90c24b-291b-5da5-be64-87d488d952cc
-- title:
--   The original centred reflected Lévy driver has one full path law at every start
-- statement:
--   The same stationary increment measure extends all finite chronological prefixes, and the projective laws identify the full path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.original_centred_driver_full_law_is_independent_of_start {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (x y : ℝ) :
    (X.law x).map (fun w t => X.path 0 w - X.path t w) =
        (X.law y).map (fun w t => X.path 0 w - X.path t w) := by sorry
