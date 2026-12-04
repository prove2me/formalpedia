-- Prove2me | Theorems.hex_f8.hex_9c.Thm_DynStrings_Supplement_observation_10_3_ipm_progression
-- name    : DynStrings.Supplement.observation_10_3_ipm_progression
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T20:57:27.561001+00:00
-- url     : https://prove2.me/theorems/f89c6769-4417-5b4b-99de-a10f6eb6b981
-- title:
--   Observation 10.3 — internal matches form an arithmetic progression
-- statement:
--   If the target text is shorter than twice the pattern length, the starting positions of all occurrences of the pattern form one arithmetic progression. The parameter count is exactly the number of occurrences.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf#page=48

import Definitions.hex_83.hex_91.Def_DynStrings_Supplement_DynOps
open DynStrings DynStrings.Supplement MeasureTheory ProbabilityTheory

theorem DynStrings.Supplement.observation_10_3_ipm_progression :
    ∀ X Y : List ℕ, Y.length < 2 * X.length →
      ∃ first offset count : ℕ, (occ X Y).card = count ∧
        ∀ i, i ∈ occ X Y ↔ ∃ j < count, i = first + j * offset := by sorry
