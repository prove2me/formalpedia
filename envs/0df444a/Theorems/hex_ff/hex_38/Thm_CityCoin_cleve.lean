-- Prove2me | Theorems.hex_ff.hex_38.Thm_CityCoin_cleve
-- name    : CityCoin.cleve
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T02:14:17.711146+00:00
-- url     : https://prove2.me/theorems/ff3863a9-b01c-51ce-bd49-1bd7bbe41cf3
-- title:
--   Cleve: fair coin flipping is impossible
-- statement:
--   For every $r\ge1$ and every $r$-message two-party coin-flipping protocol whose honest parties always agree, one of the parties has a fail-stop strategy (abort decisions computed from its own coins and the transcript) that biases the other party's output by at least $1/(8r-2)$.
-- source:
--   Cleve, Limits on the Security of Coin Flips when Half the Processors Are Faulty, STOC 1986, https://doi.org/10.1145/12130.12168

import Mathlib
import Definitions.hex_0f.hex_cd.Def_CityCoin

namespace CityCoin

/-- **Cleve 1986: fair coin flipping is impossible.** In every `r`-message two-party
coin-flipping protocol (`r ≥ 1`) whose honest parties always agree, one of the parties has a
fail-stop strategy that biases the other party's output by at least `1/(8r - 2)`. -/
theorem cleve (P : Protocol) (r : ℕ) (hr : 0 < r) (hP : P.Agree r) :
    (∃ ab : P.RA → List P.M → Bool, 1 / (8 * (r : ℝ) - 2) ≤ P.biasA r ab) ∨
      (∃ ab : P.RB → List P.M → Bool, 1 / (8 * (r : ℝ) - 2) ≤ P.biasB r ab) := by sorry

end CityCoin
