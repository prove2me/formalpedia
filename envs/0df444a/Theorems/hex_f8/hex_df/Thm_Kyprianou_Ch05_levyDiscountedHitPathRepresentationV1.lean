-- Prove2me | Theorems.hex_f8.hex_df.Thm_Kyprianou_Ch05_levyDiscountedHitPathRepresentationV1
-- name    : Kyprianou.Ch05.levyDiscountedHitPathRepresentationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:48:09.149203+00:00
-- url     : https://prove2.me/theorems/f8df308d-dd56-4167-9df7-82bd57ce5be2
-- title:
--   Jointly measurable path functional for discounted positive hitting payoffs
-- statement:
--   A single jointly measurable path functional represents the discounted positive hitting payoff for each target level almost surely. Use the Chapter 3 closed-hit approximation theorem and rational open-neighbourhood observations, then compose with the measurable discount.
-- source:
--   Bretagnolle (1971), Theorem 3; Kyprianou (2006), Chapter 3

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyDiscountedHitPathRepresentationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) :
    ∃ g : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable g ∧
      ∀ x : ℝ, ∀ᵐ w ∂P,
        g (x, fun t => X t w) =
          ⨆ t : Ioi (0 : ℝ≥0),
            if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 := by sorry
