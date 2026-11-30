-- Prove2me | Theorems.hex_e4.hex_8a.Thm_Kyprianou_Ch05_levyNullRangeAtomlessPolarV1
-- name    : Kyprianou.Ch05.levyNullRangeAtomlessPolarV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:58:02.532919+00:00
-- url     : https://prove2.me/theorems/e48a5730-9b8a-4b0b-81bc-2a570538d0da
-- title:
--   Point polarity for atomless Lévy processes with null compact closed ranges
-- statement:
--   Bretagnolle's point hitting argument: Tonelli gives almost every level polar, and the strong Markov property, quasi-left-continuity and the no-atom property upgrade the conclusion to every level. Treat positive return time at zero explicitly.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorems 3 and 8; independent reduction of original obligations.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.levyNullRangeAtomlessPolarV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P)
    (hAtom : ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, P {ω | X t ω = x} = 0)
    (hRange : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      volume (closure ((fun t => X t ω) '' Icc 0 T)) = 0) :
    ∀ x : ℝ, P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = x} = 0 := by sorry
