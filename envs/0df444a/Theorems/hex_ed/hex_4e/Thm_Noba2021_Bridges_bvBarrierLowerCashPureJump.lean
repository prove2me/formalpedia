-- Prove2me | Theorems.hex_ed.hex_4e.Thm_Noba2021_Bridges_bvBarrierLowerCashPureJump
-- name    : Noba2021.Bridges.bvBarrierLowerCashPureJump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:47:07.709606+00:00
-- url     : https://prove2.me/theorems/ed4ea453-015d-5877-a5d0-66d7562d15d6
-- title:
--   Nonnegative BV drift makes actual lower cash regulation purely atomic on compact horizons
-- statement:
--   Use the signed-jump representation, canonical fixed point for positive bands, and the zero-reserve equation for a zero band.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.bvBarrierLowerCashPureJump {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} M.ν)
    (hDrift : 0 ≤ M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν))
    (a x : ℝ) (ha : 0 ≤ a) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ S : Set ℝ, S.Countable ∧
      ((pathMeasure (fun t => (barrier M a x).R t ω)).restrict (Ioc 0 (T:ℝ))) Sᶜ=0 := by sorry
