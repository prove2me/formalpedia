-- Prove2me | Theorems.hex_f1.hex_e3.Thm_MacWilliamsChi2Coding_apriori_plotkin_shortened_identity
-- name    : MacWilliamsChi2Coding.apriori_plotkin_shortened_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:29:57.403625+00:00
-- url     : https://prove2.me/theorems/f1e3c4e4-fc6d-52ab-aebc-e1197a4c2b96
-- title:
--   Apriori plotkin shortened identity: Theorem 3.1(d) (Master Algebraic Identity for A Priori Variance-Sharpened Plotkin):
-- statement:
--   Theorem 3.1(d) (Master Algebraic Identity for A Priori Variance-Sharpened Plotkin):
--       For M = q * Qm (where Qm = q^(k-1)), multiplying (mu_+ - sigma_+^2 / (n - mu_+))
--       by q^2 * n * (M - 1) * (Qm - 1) cancels a full factor of (M - 1) and yields
--       the shortened Plotkin ceiling minus the A2^perp penalty.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.apriori_plotkin_shortened_identity` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L475-L532

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.apriori_plotkin_shortened_identity (q Qm n twoA2 : Int) :
    let M := q * Qm
    q * n * (M * n * (q - 1)) * (Qm - 1)
    - M * (n * (q - 1) * (M - 1 - n * (q - 1)) + (M - 1) * twoA2)
    = (M - 1) * (M * (q - 1) * n * (n - 1) - M * twoA2) := by sorry
