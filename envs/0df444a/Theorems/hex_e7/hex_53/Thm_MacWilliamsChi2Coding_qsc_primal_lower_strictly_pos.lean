-- Prove2me | Theorems.hex_e7.hex_53.Thm_MacWilliamsChi2Coding_qsc_primal_lower_strictly_pos
-- name    : MacWilliamsChi2Coding.qsc_primal_lower_strictly_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:33:05.607524+00:00
-- url     : https://prove2.me/theorems/e7537069-7d63-5482-9078-4a86a627ac68
-- title:
--   Qsc primal lower strictly pos: Theorem 5.1(c) (Strict Positivity of L_pr on (0, 1 - 1/q]):
-- statement:
--   Theorem 5.1(c) (Strict Positivity of L_pr on (0, 1 - 1/q]):
--       Whenever A_d > 0 and x > 0, A_d * x^d > 0 strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.qsc_primal_lower_strictly_pos` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1194-L1204

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.qsc_primal_lower_strictly_pos (Ad d : Nat) (x : Q)
    (hAd : 0 < Ad) (hx : Q.lt (Q.ofNat 0) x) :
    Q.lt (Q.ofNat 0) (Q.mul (Q.ofNat Ad) (Q.pow x d)) := by sorry
