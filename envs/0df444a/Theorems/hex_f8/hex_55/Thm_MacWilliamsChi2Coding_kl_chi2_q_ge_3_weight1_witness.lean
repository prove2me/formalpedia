-- Prove2me | Theorems.hex_f8.hex_55.Thm_MacWilliamsChi2Coding_kl_chi2_q_ge_3_weight1_witness
-- name    : MacWilliamsChi2Coding.kl_chi2_q_ge_3_weight1_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:30:57.807255+00:00
-- url     : https://prove2.me/theorems/f85553f7-240e-5a1e-95d2-13f7d15b5c8e
-- title:
--   Kl chi2 q ge 3 weight1 witness (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.kl_chi2_q_ge_3_weight1_witness` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L993-L995

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.kl_chi2_q_ge_3_weight1_witness (q : Nat) (hq : 3 ≤ q) :
    ∃ a b : Nat, 1 ≤ a ∧ a < q ∧ 1 ≤ b ∧ b < q ∧ a ≠ b := by sorry
