-- Prove2me | Theorems.hex_a8.hex_a7.Thm_PowerSumGCD_gcd_eq_prod_primeFactors_filter
-- name    : PowerSumGCD.gcd_eq_prod_primeFactors_filter
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T16:21:59.622719+00:00
-- url     : https://prove2.me/theorems/a8a7d0c7-b00e-4ff1-8dce-ab074fdc3fbb
-- title:
--   For a squarefree modulus, the gcd with `a` is the product of the prime factors that
-- statement:
--   For a squarefree modulus, the gcd with `a` is the product of the prime factors that
--   divide `a`.
--
--   ```lean
--   theorem PowerSumGCD.gcd_eq_prod_primeFactors_filter(a N : ℕ) (hN : Squarefree N) :
--       Nat.gcd a N = ∏ r ∈ N.primeFactors.filter (fun r => r ∣ a), r := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/PowerSumGCDGeneral.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/PowerSumGCDGeneral.lean#L34

-- Thm stub generated from Novelty/PowerSumGCDGeneral.lean
import Mathlib
import Definitions.hex_8b.hex_ef.Def_Novelty_PowerSumGCDCarmichael
import Definitions.hex_1d.hex_74.Def_Novelty_PowerSumGCDGeneral

/-!
# The power-sum gcd for arbitrary squarefree moduli, and the first-hit exponent

The semiprime analysis of `Novelty.PowerSumGCDFactoring` and
`Novelty.PowerSumGCDCarmichael` is a shadow of a statement about *every* squarefree
modulus: for `k > 0`,

  `gcd(F(N,k), N) = ∏ { r prime, r ∣ N, (r-1) ∤ k }`.

So the power-sum gcd is a *spectral read-out* of the multiplicative orders in `N`:
it deletes exactly those primes `r` for which `k` is a multiple of `r - 1`.  Its trivial
locus is the multiples of the Carmichael exponent `λ(N) = lcm_{r ∣ N} (r-1)`, and the
power sum itself is periodic mod `N` with that period (Korselt's criterion in disguise).

## Main results

* `gcd_eq_prod_primeFactors_filter` : for squarefree `N`, `gcd(a,N)` is the product of the
  primes of `N` that divide `a`;
* `gcd_powerSum_squarefree` : the product formula displayed above;
* `carmichaelSF` and `gcd_powerSum_eq_one_iff_squarefree` : the trivial locus of the gcd
  is exactly the set of multiples of the Carmichael exponent;
* `modEq_of_forall_prime_modEq` and `powerSum_modEq_add_period_squarefree` : Korselt-type
  periodicity of the power sum for arbitrary squarefree moduli;
* `gcd_powerSum_eq_self_iff`, `gcd_powerSum_eq_self_of_lt_min`,
  `gcd_powerSum_lt_self_at_min` : the *first hit* of the semiprime search happens exactly
  at `k = min(p-1, q-1)`, which is the source of the `O(N^{3/2})` cost of the method.
-/

open Finset

open PowerSumGCD

theorem PowerSumGCD.gcd_eq_prod_primeFactors_filter(a N : ℕ) (hN : Squarefree N) :
    Nat.gcd a N = ∏ r ∈ N.primeFactors.filter (fun r => r ∣ a), r := by sorry
