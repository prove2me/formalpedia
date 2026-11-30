-- Prove2me | Theorems.hex_74.hex_8b.Thm_PowerSumReveal_powerSum_cast_eq_range
-- name    : PowerSumReveal.powerSum_cast_eq_range
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T01:36:15.881096+00:00
-- url     : https://prove2.me/theorems/748b21df-b5eb-440a-bb20-8e2224302d2e
-- title:
--   The interval `[1, N]` and the interval `[0, N)` have the same `k`-th power sum
-- statement:
--   The interval `[1, N]` and the interval `[0, N)` have the same `k`-th power sum
--   modulo `p` whenever `k ≥ 1` and `p ∣ N`.
--
--   ```lean
--   theorem PowerSumReveal.powerSum_cast_eq_range(p N : ℕ) [NeZero p] {k : ℕ} (hk : k ≠ 0)
--       (hN : (N : ZMod p) = 0) :
--       ((powerSum N k : ℕ) : ZMod p) = ∑ a ∈ range N, (a : ZMod p) ^ k := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Geometry/PowerSumFactorReveal.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Geometry/PowerSumFactorReveal.lean#L94

-- Thm stub generated from Geometry/PowerSumFactorReveal.lean
import Mathlib
import Definitions.hex_0c.hex_56.Def_Geometry_PowerSumFactorReveal

/-!
# Power-sum GCD factor reveal

For a modulus `N` put

`powerSum N k = ∑_{a = 1}^{N} a ^ k`.

The main result of this file is a *complete* description of `gcd (powerSum N k) N`
when `N = p * q` is a semiprime and `k ≥ 1`:

`gcd (powerSum (p*q) k, p*q) = (if (p-1) ∣ k then 1 else p) * (if (q-1) ∣ k then 1 else q)`.

The mechanism is a two-step reduction.

* *Periodicity.* The interval `[1, N]` with `N = p * m` covers every residue class
  modulo `p` exactly `m` times, so `powerSum (p*m) k ≡ m * ∑_{x ∈ ZMod p} x^k (mod p)`.
* *Fermat.* For `k ≥ 1`, `∑_{x ∈ ZMod p} x^k = -1` if `(p-1) ∣ k` and `= 0` otherwise.

Consequently `p ∣ powerSum (p*m) k ↔ ¬ (p-1) ∣ k` (when `p ∤ m`), and the gcd formula
follows from multiplicativity of `Nat.gcd` over coprime factors.

Specialising to `k = p - 1` gives the advertised **factor reveal**:
`gcd (powerSum (p*q) (p-1), p*q) = q` whenever `(q-1) ∤ (p-1)`.

## Main results

* `PowerSumReveal.sum_pow_zmod` — Fermat power-sum over `ZMod p`.
* `PowerSumReveal.powerSum_cast` — the periodicity reduction, in `ZMod p`.
* `PowerSumReveal.prime_dvd_powerSum_iff` — divisibility criterion.
* `PowerSumReveal.gcd_powerSum_semiprime` — the master gcd formula.
* `PowerSumReveal.powerSum_factor_reveal` — Theorem 1 (factor reveal at `k = p-1`).
-/

open PowerSumReveal

open Finset



/-! ## Step 1: the Fermat power sum over `ZMod p` -/


/-! ## Step 2: periodicity of `a ↦ a mod p` on an interval of length `p * m` -/

theorem PowerSumReveal.powerSum_cast_eq_range(p N : ℕ) [NeZero p] {k : ℕ} (hk : k ≠ 0)
    (hN : (N : ZMod p) = 0) :
    ((powerSum N k : ℕ) : ZMod p) = ∑ a ∈ range N, (a : ZMod p) ^ k := by sorry
