-- Prove2me | Theorems.hex_f2.hex_c5.Thm_Noba2021_Bridges_stieltjesGridCellFunctionIntegral
-- name    : Noba2021.Bridges.stieltjesGridCellFunctionIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:00.089369+00:00
-- url     : https://prove2.me/theorems/f2c5e148-84ac-5a4b-b70f-8b1082ecec1d
-- title:
--   Exact integration of the regulator chord step function
-- statement:
--   The integral of any cellwise weight against actual regulator Stieltjes cash equals the weighted sum of its path increments.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesGridCellFunctionIntegral (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) (g : ℕ → ℝ) :
    let Cell (i : ℕ) := Ioc (t i:ℝ) (t (i+1):ℝ)
    let step (s : ℝ) := ∑ i ∈ Finset.range N, (Cell i).indicator (fun _ => g i) s
    Integrable step (pathMeasure A) ∧
    (∫ s, step s ∂pathMeasure A) =
      ∑ i ∈ Finset.range N, g i*(A (t (i+1))-A (t i)) := by sorry
