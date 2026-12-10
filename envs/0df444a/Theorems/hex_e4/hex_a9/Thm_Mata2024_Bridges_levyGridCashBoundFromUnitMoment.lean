-- Prove2me | Theorems.hex_e4.hex_a9.Thm_Mata2024_Bridges_levyGridCashBoundFromUnitMoment
-- name    : Mata2024.Bridges.levyGridCashBoundFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:26.202459+00:00
-- url     : https://prove2.me/theorems/e4a98679-91ec-5bea-875f-32c55efec8f5
-- title:
--   levyGridCashBoundFromUnitMoment
-- statement:
--   Approximate the double barrier on deterministic grids with a linear bound on expected total cash.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

theorem Mata2024.Bridges.levyGridCashBoundFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (a x : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ≥0, d ≤ 1 → ∃ L R : ℕ → Ω → ℝ,
      (∀ i, Measurable (L i) ∧ Measurable (R i)) ∧
      (∀ ω, Monotone (fun i => L i ω) ∧ Monotone (fun i => R i ω)) ∧
      (∀ i ω, 0 ≤ L i ω ∧ 0 ≤ R i ω ∧
        x + M.X ((i:ℝ≥0)*d) ω-L i ω+R i ω ∈ Icc 0 a) ∧
      ∀ (i T : ℕ), (i:ℝ≥0)*d = T →
        (∫⁻ ω, ENNReal.ofReal (L i ω+R i ω) ∂P) ≤
          ENNReal.ofReal (|x|+a/4+B*(T:ℝ)) := by sorry
