-- Prove2me | Theorems.hex_fd.hex_88.Thm_Noba2021_Bridges_temporalCharacteristicComponents
-- name    : Noba2021.Bridges.temporalCharacteristicComponents
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:09:34.540101+00:00
-- url     : https://prove2.me/theorems/fd88255d-b208-5619-82f6-95729e1a377c
-- title:
--   Real and imaginary characteristic exponent at arbitrary time
-- statement:
--   The benchmark exact Lévy characteristic exponent splits into compensated real and imaginary integrals at every time.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.temporalCharacteristicComponents {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ Ψ : ℝ → ℂ, (∀ (t : ℝ≥0) ξ, charFun (P.map (M.X t)) ξ =
        Complex.exp ((↑(t:ℝ) : ℂ) * Ψ ξ)) ∧
      (∀ ξ, Integrable (fun z : ℝ => 1-Real.cos (ξ*z)) M.ν ∧
        - (Ψ ξ).re = (M.σ2 : ℝ) * ξ ^ 2 / 2 + ∫ z, (1-Real.cos (ξ*z)) ∂M.ν) ∧
      (∀ ξ, (Ψ ξ).im = M.γ*ξ + ∫ z, Real.sin (ξ*z) -
        (if |z| < 1 then ξ*z else 0) ∂M.ν) := by sorry
