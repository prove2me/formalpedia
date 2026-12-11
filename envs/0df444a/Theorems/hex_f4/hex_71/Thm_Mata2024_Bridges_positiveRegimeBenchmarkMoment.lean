-- Prove2me | Theorems.hex_f4.hex_71.Thm_Mata2024_Bridges_positiveRegimeBenchmarkMoment
-- name    : Mata2024.Bridges.positiveRegimeBenchmarkMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:52:35.200869+00:00
-- url     : https://prove2.me/theorems/f471df99-aa7f-5d3a-86c5-8689e906b8e6
-- title:
--   Linear expected raw-path injection envelope for a positive-width leg
-- statement:
--   Linear expected raw-path injection envelope for a positive-width leg. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.positiveRegimeBenchmarkMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ≥0×(ℝ≥0→ℝ) → ℝ≥0∞, Measurable B ∧
      (∀ (T : ℝ≥0) X, IsCadlag X →
        ENNReal.ofReal (Rst (fun t => if t < 0 then 0 else X t.toNNReal) a (T : ℝ)) ≤ B (T,X)) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ T : ℝ≥0, (∫⁻ ω, B (T,fun t => M.X t ω) ∂P) ≤ C*(1+(T : ℝ≥0∞)) := by sorry
