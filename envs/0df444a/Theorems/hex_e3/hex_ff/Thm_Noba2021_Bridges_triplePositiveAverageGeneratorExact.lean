-- Prove2me | Theorems.hex_e3.hex_ff.Thm_Noba2021_Bridges_triplePositiveAverageGeneratorExact
-- name    : Noba2021.Bridges.triplePositiveAverageGeneratorExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:33.81807+00:00
-- url     : https://prove2.me/theorems/e3ffa783-33c0-5568-b0b3-7b085672a18d
-- title:
--   The generator commutes with triple positive averaging at every nonnegative reserve
-- statement:
--   Apply exact one-step averaging and control the positive shifts through all three integrations.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_64.hex_87.Thm_Noba2021_Bridges_positiveAverageGeneratorExact
import Theorems.hex_3f.hex_7c.Thm_Noba2021_Bridges_positiveAverageRetainsClass
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.triplePositiveAverageGeneratorExact {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (β q ε : ℝ) (hβ : 0<β) (hε : 0<ε) (hw : Slopes w β) :
    let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
    let H (y : ℝ) := generator M w d e y-q*w y
    let G := A (A (A w))
    ∀ x≥0, generator M G (deriv G) (iteratedDeriv 2 G) x-q*G x =
      A (A (A H)) x := by sorry
