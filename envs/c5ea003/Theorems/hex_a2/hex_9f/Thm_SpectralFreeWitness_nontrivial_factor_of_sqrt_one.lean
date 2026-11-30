-- Prove2me | Theorems.hex_a2.hex_9f.Thm_SpectralFreeWitness_nontrivial_factor_of_sqrt_one
-- name    : SpectralFreeWitness.nontrivial_factor_of_sqrt_one
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-13T04:52:11.327764+00:00
-- url     : https://prove2.me/theorems/a29f02e4-0e6e-470a-a516-6a292c4169ed
-- title:
--   A non-trivial square root of `1` modulo `N` yields a non-trivial divisor.
-- statement:
--   A non-trivial square root of `1` modulo `N` yields a non-trivial divisor.
--
--   ```lean
--   theorem SpectralFreeWitness.nontrivial_factor_of_sqrt_one(N : ℕ) (x : ℤ) (hN : 2 ≤ N)
--       (hsq : (N : ℤ) ∣ (x - 1) * (x + 1)) (h1 : ¬ (N : ℤ) ∣ (x - 1))
--       (h2 : ¬ (N : ℤ) ∣ (x + 1)) :
--       Int.gcd (x - 1) (N : ℤ) ∣ N ∧ 1 < Int.gcd (x - 1) (N : ℤ) ∧
--         Int.gcd (x - 1) (N : ℤ) < N := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Speculative/AutoResearch/SpectralFreeWitnessSharp.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Speculative/AutoResearch/SpectralFreeWitnessSharp.lean#L190

-- Thm stub generated from Speculative/AutoResearch/SpectralFreeWitnessSharp.lean
import Mathlib
import Definitions.hex_4d.hex_de.Def_Speculative_AutoResearch_SpectralFreeWitness
/-
# Sharpness, rigidity, and the arithmetic payload of the spectral free-witness

Adversarial follow-up to `Algebra.SpectralFreeWitness`:

* `heatReturn_injective` — **rigidity**: on the range `r ≤ N` the single heat-kernel
  value determines the order, so `r ↦ p_n(e)` is injective there.
* `heatReturn_approx_multiplicative` — an **honest correction** to the claim that the
  heat-kernel witness is "non-multiplicative": as a *function of the order* the witness
  value is multiplicative up to `1/N²`, since it is `1/r` to that accuracy.  Only the
  *mechanism* (a spectral aggregate) is non-multiplicative, not the witness value.
* `dyadicEigen_mersenne_ge`, `dyadic_gap_isTheta` — **sharpness**: for the Mersenne
  cycle length `r = 2^M - 1` the top nontrivial dyadic eigenvalue is at least
  `1 - 106/(M+1)`, so the spectral gap of the lacunary dyadic walk really is
  `Θ(1/M)`; the `O((log N)²)` mixing time cannot be improved to `O(log N)`
  by this generator set.
* `nontrivial_factor_of_sqrt_one`, `factor_from_even_order` — the **arithmetic
  payload**: a recovered even order with a non-trivial square root of `1` splits `N`.

No `sorry`, no `native_decide`.
-/


open SpectralFreeWitness

open Finset Real

/-! ## 1. Rigidity of the witness -/


/-! ## 2. The witness value is (approximately) multiplicative -/


/-! ## 3. Sharpness of the spectral gap -/



/-! ## 4. Arithmetic payload: a recovered order splits `N` -/

theorem SpectralFreeWitness.nontrivial_factor_of_sqrt_one(N : ℕ) (x : ℤ) (hN : 2 ≤ N)
    (hsq : (N : ℤ) ∣ (x - 1) * (x + 1)) (h1 : ¬ (N : ℤ) ∣ (x - 1))
    (h2 : ¬ (N : ℤ) ∣ (x + 1)) :
    Int.gcd (x - 1) (N : ℤ) ∣ N ∧ 1 < Int.gcd (x - 1) (N : ℤ) ∧
      Int.gcd (x - 1) (N : ℤ) < N := by sorry
