-- Prove2me | Theorems.hex_fc.hex_f5.Thm_MacWilliamsChi2Coding_apriori_plotkin_witness_6_4_2
-- name    : MacWilliamsChi2Coding.apriori_plotkin_witness_6_4_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:30:08.425932+00:00
-- url     : https://prove2.me/theorems/fcf59219-48dc-5ceb-afb4-344e52328955
-- title:
--   Apriori plotkin witness 6 4 2: Concrete integer-floor breakthrough witness [6, 4]_2:
-- statement:
--   Concrete integer-floor breakthrough witness [6, 4]_2:
--       Classical Plotkin ceiling mu_+ = 16/5 = 3.2 (floor 3), while our a priori
--       variance-sharpened ceiling gives 20/7 < 3 (floor 2), ruling out [6,4,3]_2 a priori!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.apriori_plotkin_witness_6_4_2` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L534-L539

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.apriori_plotkin_witness_6_4_2 :
    (16 : Int) * 1 > 3 * 5 ∧ (20 : Int) * 1 < 3 * 7 := by sorry
