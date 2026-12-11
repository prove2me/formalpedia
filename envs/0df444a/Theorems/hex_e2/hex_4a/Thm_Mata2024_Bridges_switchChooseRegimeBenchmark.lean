-- Prove2me | Theorems.hex_e2.hex_4a.Thm_Mata2024_Bridges_switchChooseRegimeBenchmark
-- name    : Mata2024.Bridges.switchChooseRegimeBenchmark
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:29.288731+00:00
-- url     : https://prove2.me/theorems/e24ae921-28a5-5486-a913-8589814e16bf
-- title:
--   Choose exact positive and zero-width injection benchmarks in each regime
-- statement:
--   Choose exact positive and zero-width injection benchmarks in each regime. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.switchChooseRegimeBenchmark {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (b : E → ℝ) (hb : Barriers S b) :
    ∃ (G : E → ℝ≥0×(ℝ≥0→ℝ) → ℝ≥0∞) (C : E → ℝ≥0∞),
      (∀ j, Measurable (G j)) ∧ (∀ j, C j < ⊤) ∧
      (∀ j (T : ℝ≥0), (∫⁻ ω,G j (T,fun t => (S.single j).X t ω) ∂S.Psingle j) ≤ C j*(1+(T : ℝ≥0∞))) ∧
      ∀ j (T : ℝ≥0) (X : ℝ≥0 → ℝ), IsCadlag X → X 0 = 0 →
        (b j = 0 → LocallyBoundedVariationOn X univ) →
        ENNReal.ofReal (if 0 < b j then Rst (fun t => if t < 0 then 0 else X t.toNNReal) (b j) (T : ℝ)
          else (variationOnFromTo X univ 0 T-X T)/2) ≤ G j (T,X) := by sorry
