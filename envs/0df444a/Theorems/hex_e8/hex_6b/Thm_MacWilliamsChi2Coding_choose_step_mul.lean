-- Prove2me | Theorems.hex_e8.hex_6b.Thm_MacWilliamsChi2Coding_choose_step_mul
-- name    : MacWilliamsChi2Coding.choose_step_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:33:41.524159+00:00
-- url     : https://prove2.me/theorems/e86bb379-1ee1-529b-b99c-11206084d7b4
-- title:
--   Choose step mul: Helper: step relation (b + 1) * C(a, b + 1) = (a - b) * C(a, b) for b <= a
-- statement:
--   Helper: step relation (b + 1) * C(a, b + 1) = (a - b) * C(a, b) for b <= a.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.choose_step_mul` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L894-L922

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.choose_step_mul (a b : Nat) (hb : b ≤ a) :
    (b + 1) * choose a (b + 1) = (a - b) * choose a b := by sorry
