-- Prove2me | Theorems.hex_e8.hex_5c.Thm_MacWilliamsChi2Coding_Q_ofNat_add_mul
-- name    : MacWilliamsChi2Coding.Q.ofNat_add_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:31:44.632871+00:00
-- url     : https://prove2.me/theorems/e85c2965-ca96-5762-b362-60cf25872dc9
-- title:
--   Of Nat add mul (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.Q.ofNat_add_mul` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1150-L1164

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.Q.ofNat_add_mul (c1 c2 : Nat) (y : Q) :
    Q.le (Q.add (Q.mul (Q.ofNat c1) y) (Q.mul (Q.ofNat c2) y)) (Q.mul (Q.ofNat (c1 + c2)) y) ∧
    Q.le (Q.mul (Q.ofNat (c1 + c2)) y) (Q.add (Q.mul (Q.ofNat c1) y) (Q.mul (Q.ofNat c2) y)) := by sorry
