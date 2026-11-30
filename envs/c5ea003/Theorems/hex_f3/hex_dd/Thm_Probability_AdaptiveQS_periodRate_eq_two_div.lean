-- Prove2me | Theorems.hex_f3.hex_dd.Thm_Probability_AdaptiveQS_periodRate_eq_two_div
-- name    : Probability.AdaptiveQS.periodRate_eq_two_div
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T23:53:43.579107+00:00
-- url     : https://prove2.me/theorems/f3ddec48-7280-4c64-8e86-9df69dbc25f4
-- title:
--   An admissible odd prime has rate exactly `2 / p`.
-- statement:
--   An admissible odd prime has rate exactly `2 / p`.
--
--   ```lean
--   theorem Probability.AdaptiveQS.periodRate_eq_two_div{p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {N : ℤ}
--       (hN : ((N : ZMod p)) ≠ 0) (h : IsSquare ((N : ZMod p))) :
--       periodRate N p = 2 / p := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/AdaptiveQSResidueRate.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/AdaptiveQSResidueRate.lean#L123

-- Thm stub generated from Probability/AdaptiveQSResidueRate.lean
import Mathlib
import Definitions.hex_bf.hex_49.Def_Probability_AdaptiveQSAllocation
import Definitions.hex_3e.hex_75.Def_Probability_AdaptiveQSResidueRate
import Definitions.hex_5d.hex_3e.Def_Probability_AdaptiveQSSkipFlip
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license.

# The exact per-period rate of a factor-base prime, and the QR dial it induces

Third cycle on experiment 559.  `Probability.AdaptiveQSSkipFlip` shows that a prime for
which `N` is a quadratic **non**-residue divides no sieve value at all
(`nonresidue_not_dvd_qsValue`).  That is only the null half of the mechanism.  This file
proves the *live* half exactly, and thereby computes the dial the experiment used.

For an odd prime `p` with `N ≢ 0`, the congruence `x² ≡ N (mod p)` has

* exactly `2` solutions per period when `N` is a quadratic residue
  (`card_sq_eq_two_of_isSquare`), and
* exactly `0` otherwise (`card_sq_eq_zero_of_not_isSquare`).

So the per-period hit rate of a factor-base prime is exactly `2/p` or `0`
(`periodRate_eq_two_div`, `periodRate_eq_zero`) — the `QR(≤100)` dial is not a heuristic
proxy for the rate, it *is* the rate, up to the deterministic factor `2/p`.  Three
consequences are then formalised.

* `periodRate_antitone_on_admissible` — among admissible primes the rate is decreasing in
  `p`: small admissible primes carry the yield.  This is the structural reason the
  rate-concentrator gains and inverse-rate spreading loses.
* `factorBase_skip_throughput_ge` — the end-to-end deployment statement: skipping a
  factor base by the rate dial never lowers the throughput, and
  `factorBase_skip_throughput_gt` gives the strict gain as soon as one genuinely worse
  prime is deferred.
* `nullPrime_transfer_gain` — moving budget off an inadmissible prime onto an admissible
  one strictly increases the yield, which is the "defer, don't sieve deeper" instrument in
  its exact arithmetic form.
-/

open Probability.AdaptiveQS

open Finset

/-! ## Exact solution counts -/



/-! ## The rate dial -/

theorem Probability.AdaptiveQS.periodRate_eq_two_div{p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {N : ℤ}
    (hN : ((N : ZMod p)) ≠ 0) (h : IsSquare ((N : ZMod p))) :
    periodRate N p = 2 / p := by sorry
