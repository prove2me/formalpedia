-- Prove2me | Theorems.hex_1e.hex_d6.Thm_RLHF_prime_discovery
-- name    : RLHF.prime_discovery
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T22:47:04.801332+00:00
-- url     : https://prove2.me/theorems/1ed614c9-56ff-4798-9593-64ea6373dcdf
-- title:
--   Prime discovery under a short KL leash.
-- statement:
--   **Prime discovery under a short KL leash.**  If `β log N ≤ log 2`, the RLHF-aligned
--   policy for the von Mangoldt reward emits a prime power with probability at least `1/2`.
--
--   ```lean
--   theorem RLHF.prime_discovery{β : ℝ} {N : ℕ} (hN : 2 ≤ N) (hβ : 0 < β)
--       (hthr : β * Real.log N ≤ Real.log 2) :
--       haveI : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega : 0 < N)
--       (1 : ℝ) / 2
--         ≤ ∑ i ∈ primePowerResponses N, gibbsPolicy β (vonMangoldtReward N) (unifRef N) i := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `NumberTheory/RLHFPrimeDiscovery.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/NumberTheory/RLHFPrimeDiscovery.lean#L93

-- Thm stub generated from NumberTheory/RLHFPrimeDiscovery.lean
import Mathlib
import Definitions.hex_61.hex_29.Def_NumberTheory_RLHFGibbsVariational
import Definitions.hex_69.hex_64.Def_NumberTheory_RLHFPrimeDiscovery
import Definitions.hex_f9.hex_11.Def_NumberTheory_RLHFTemperatureSpectrum

/-!
# Reward hacking finds the primes: a quantitative low-temperature theorem

Take the response space `{1, …, N}`, the uniform SFT reference, and the von Mangoldt
reward `Λ`.  The aligned (Gibbs) policy then has the explicit arithmetic form

`π_β(n) ∝ e^{Λ(n)/β} = p^{1/β}` if `n = p^k` is a prime power, and `∝ 1` otherwise.

**Main theorem** (`RLHF.prime_discovery`): as soon as the KL coefficient satisfies
`β log N ≤ log 2`, the aligned policy emits a **prime power** with probability at least
`1/2`.  In other words, a neurosymbolic reward built from the von Mangoldt function
provably drives the aligned model onto the primes once the KL leash is short enough — a
quantitative form of "reward hacking discovers arithmetic structure".

Supporting results: `RLHF.gibbs_vonMangoldt_apply` (closed form of the aligned policy),
`RLHF.sum_nonPrimePow_weight_le` (the non-prime-power mass is at most `N`), and
`RLHF.two_weight_ge` (the response `2` alone already carries weight `≥ N`).
-/

open RLHF

open Finset ArithmeticFunction

theorem RLHF.prime_discovery{β : ℝ} {N : ℕ} (hN : 2 ≤ N) (hβ : 0 < β)
    (hthr : β * Real.log N ≤ Real.log 2) :
    haveI : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega : 0 < N)
    (1 : ℝ) / 2
      ≤ ∑ i ∈ primePowerResponses N, gibbsPolicy β (vonMangoldtReward N) (unifRef N) i := by sorry
