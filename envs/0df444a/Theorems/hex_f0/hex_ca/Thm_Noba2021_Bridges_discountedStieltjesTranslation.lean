-- Prove2me | Theorems.hex_f0.hex_ca.Thm_Noba2021_Bridges_discountedStieltjesTranslation
-- name    : Noba2021.Bridges.discountedStieltjesTranslation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:27:17.382005+00:00
-- url     : https://prove2.me/theorems/f0caf6dc-d673-5c80-b4ab-2cad70ef1a78
-- title:
--   Restarted Stieltjes cash discounts by the exponential of its anchor time
-- statement:
--   Push the Stieltjes measure through translation and factor the exponential discount.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_98.hex_75.Thm_Noba2021_Bridges_stieltjesTranslation
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.discountedStieltjesTranslation (A : StieltjesFunction ℝ) (s q : ℝ) :
    ∃ B : StieltjesFunction ℝ, (∀ t, B t = A (s+t)) ∧
      (∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂A.measure) =
        ENNReal.ofReal (Real.exp (-q*s)) *
          ∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂B.measure := by sorry
