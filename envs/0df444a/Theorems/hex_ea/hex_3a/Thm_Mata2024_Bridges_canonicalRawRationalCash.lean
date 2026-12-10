-- Prove2me | Theorems.hex_ea.hex_3a.Thm_Mata2024_Bridges_canonicalRawRationalCash
-- name    : Mata2024.Bridges.canonicalRawRationalCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:48:50.212737+00:00
-- url     : https://prove2.me/theorems/ea3af3fe-a19f-5511-9abe-e3163f6be6c3
-- title:
--   Measurable two-sided regulator on rational time
-- statement:
--   Use the actual fixed-band iteration and the measurable rational regulator paths.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_36.hex_d5.Thm_Kyprianou_Ch08_StorageV2_cadlag_capped_skorokhod_fixed_point
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Mathlib

set_option autoImplicit false
open Set Filter Topology Function MeasureTheory
open Kyprianou.Ch08.StorageV2.DeterministicConstruction

/-! Adapted from the measurable iteration in the accepted Avram
positive-barrier proof (Prove2Me submission 240e94d6-648d-401d-ab3e-e97ea0c4d17d). -/

open scoped NNReal ENNReal

theorem Mata2024.Bridges.canonicalRawRationalCash (a : ℝ) (ha : 0 < a) :
    ∃ B : ℚ×(NNReal→ℝ) → ℝ×ℝ, Measurable B ∧
      ∀ (T : ℚ) (X : NNReal → ℝ), ProbabilityTheory.IsCadlag X →
        B (T,X) = (Lst (fun t => if t < 0 then 0 else X t.toNNReal) a (T : ℝ),
          Rst (fun t => if t < 0 then 0 else X t.toNNReal) a (T : ℝ)) := by sorry
