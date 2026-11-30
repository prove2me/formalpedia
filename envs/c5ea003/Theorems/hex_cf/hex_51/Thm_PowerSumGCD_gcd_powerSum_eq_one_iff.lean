-- Prove2me | Theorems.hex_cf.hex_51.Thm_PowerSumGCD_gcd_powerSum_eq_one_iff
-- name    : PowerSumGCD.gcd_powerSum_eq_one_iff
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T16:21:23.257426+00:00
-- url     : https://prove2.me/theorems/cf516f0e-ed69-4232-9ac5-280a25884b22
-- title:
--   Theorem 3b (the Carmichael exponent is the zero set).
-- statement:
--   **Theorem 3b (the Carmichael exponent is the zero set).**  For `k > 0`,
--   the gcd is trivial exactly on the multiples of `λ(N)`.
--
--   ```lean
--   theorem PowerSumGCD.gcd_powerSum_eq_one_iff{p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
--       (hk : 0 < k) :
--       Nat.gcd (powerSum (p * q) k) (p * q) = 1 ↔ carmichael p q ∣ k := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/PowerSumGCDCarmichael.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/PowerSumGCDCarmichael.lean#L90

-- Thm stub generated from Novelty/PowerSumGCDCarmichael.lean
import Mathlib
import Definitions.hex_8b.hex_ef.Def_Novelty_PowerSumGCDCarmichael
import Definitions.hex_84.hex_01.Def_Novelty_PowerSumGCDFactoring

/-!
# Carmichael periodicity of the power-sum gcd, and the correct factor-recovery identity

Continuing `Novelty.PowerSumGCDFactoring`, let `N = p q` be a semiprime and

  `g(k) = gcd(F(N,k), N)`,  `F(N,k) = ∑_{a=1}^{N} a^k`.

The closed formula `gcd_powerSum_semiprime` shows `g` depends on `k` only through the
two divisibility conditions `(p-1) ∣ k`, `(q-1) ∣ k`.  Consequently `g` is periodic with
period `λ(N) = lcm(p-1, q-1)`, and `λ(N)` is *exactly* the minimal period; indeed

  `g(k) = 1 ↔ λ(N) ∣ k`   (for `k > 0`),

so the Carmichael exponent is readable off the zero set of `g`.

We also prove the stronger, term-wise statement that the power sum itself is periodic
modulo `N` (`powerSum_modEq_add_period`), which is the Korselt/Carmichael congruence
`a^{k+λ} ≡ a^k (mod N)` summed over `a`.

## Critique of the naive recovery formula

The informal claim "`p + q = N - λ(N) + 1`" is **false** whenever `gcd(p-1,q-1) > 1`,
in particular for *every* product of two distinct odd primes.  The correct statement is

  `p + q + λ(N) · gcd(p-1, q-1) = N + 1`   (`sum_primes_recovery`),

and the naive formula always strictly overshoots (`naive_recovery_strict_lt`), with the
explicit witness `N = 15` (`naive_recovery_counterexample`).

## Main results

* `powerSum_modEq_add_period`, `gcd_powerSum_periodic` : periodicity;
* `gcd_powerSum_eq_one_iff` : `g(k) = 1 ↔ λ(N) ∣ k`;
* `period_dvd_of_isPeriod`, `carmichael_is_least_period` : minimality of `λ(N)`;
* `sum_primes_recovery`, `naive_recovery_strict_lt`, `naive_recovery_counterexample`.
-/

open Finset

open PowerSumGCD

theorem PowerSumGCD.gcd_powerSum_eq_one_iff{p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hk : 0 < k) :
    Nat.gcd (powerSum (p * q) k) (p * q) = 1 ↔ carmichael p q ∣ k := by sorry
