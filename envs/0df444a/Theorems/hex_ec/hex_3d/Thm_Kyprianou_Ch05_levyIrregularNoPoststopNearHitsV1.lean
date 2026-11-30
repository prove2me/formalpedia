-- Prove2me | Theorems.hex_ec.hex_3d.Thm_Kyprianou_Ch05_levyIrregularNoPoststopNearHitsV1
-- name    : Kyprianou.Ch05.levyIrregularNoPoststopNearHitsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:31:36.842083+00:00
-- url     : https://prove2.me/theorems/ec3d1fa8-519f-4512-8e81-f993fcdaa9a6
-- title:
--   Irregular countable levels cannot be hit immediately after a zero-valued stop
-- statement:
--   The countable supremum of jointly measurable rational hitting payoffs represents the immediate-hit event both at time zero and at the extended stopping time. The strong Markov path law transfers its nullity to the shifted path, with exact equality at zero stopped state.
-- source:
--   Bretagnolle (1971), Lemma 4; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactness.Compact
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyIrregularNoPoststopNearHitsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ)
    (hirreg : P {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} = 0)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    ∀ᵐ w ∂P, τ w ≠ ⊤ → X ((τ w).untopD 0) w = 0 →
      ¬ (∀ ε : ℝ≥0, 0 < ε → ∃ j : ℕ, ∃ u : ℝ≥0,
        0 < u ∧ u < ε ∧ X ((τ w).untopD 0 + u) w = y j) := by sorry
