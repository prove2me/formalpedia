-- Prove2me | Theorems.hex_f5.hex_0b.Thm_Noba2021_Bridges_boundedAtomDeficitImpliesBV
-- name    : Noba2021.Bridges.boundedAtomDeficitImpliesBV
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:58:27.665485+00:00
-- url     : https://prove2.me/theorems/f50b950c-d1a8-5c26-ae8d-47b54e4cfd14
-- title:
--   Linear nonzero mass forces bounded variation
-- statement:
--   A uniformly bounded real characteristic exponent implies zero Gaussian coefficient and finite jump measure.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a7.hex_f3.Thm_Noba2021_Bridges_realExponentBoundFromAtoms
import Theorems.hex_fd.hex_88.Thm_Noba2021_Bridges_temporalCharacteristicComponents
import Theorems.hex_49.hex_e5.Thm_Noba2021_Bridges_finiteMassFromBoundedCosine
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.boundedAtomDeficitImpliesBV {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (B : ℝ≥0) (hB : ∀ t : ℝ≥0, P {ω | M.X t ω ≠ 0} ≤ (B:ℝ≥0∞)*(t:ℝ≥0∞)) :
    BV M := by sorry
