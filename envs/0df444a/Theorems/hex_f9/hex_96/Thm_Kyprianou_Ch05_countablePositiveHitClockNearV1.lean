-- Prove2me | Theorems.hex_f9.hex_96.Thm_Kyprianou_Ch05_countablePositiveHitClockNearV1
-- name    : Kyprianou.Ch05.countablePositiveHitClockNearV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:31:23.074908+00:00
-- url     : https://prove2.me/theorems/f996c601-f21c-50e1-b588-d63bc12862f3
-- title:
--   Finite countable hitting clocks are approximated by actual hits
-- statement:
--   Use the infimum property twice, first for singleton clocks and then for actual hitting times.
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

theorem Kyprianou.Ch05.countablePositiveHitClockNearV1
    (f : ℝ≥0 → ℝ) (y : ℕ → ℝ) (s : ℝ≥0)
    (hs : (⨅ j : ℕ, sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t | 0 < t ∧ f t = y j})) = (s : WithTop ℝ≥0)) :
    (∀ j t, 0 < t → f t = y j → s ≤ t) ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ j : ℕ, ∃ t : ℝ≥0,
      0 < t ∧ s ≤ t ∧ t < s + ε ∧ f t = y j := by sorry
