-- Prove2me | Theorems.hex_2f.hex_f7.Thm_CollatzSpectral_peak_near_zero
-- name    : CollatzSpectral.peak_near_zero
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:22:48.869691+00:00
-- url     : https://prove2.me/theorems/2ff7fb9a-22c2-4d9b-a1ce-7ac595e24065
-- title:
--   The zero-frequency peak.
-- statement:
--   **The zero-frequency peak.**  Continuity at `ω = 0` forces the transform to
--   stay close to the trivial bound `N` for all small frequencies; in particular no
--   pointwise bound `‖F a ω N‖ = o(N)` can hold for all irrational `ω`.
--
--   ```lean
--   theorem CollatzSpectral.peak_near_zero(a : ℕ) (ω : ℝ) (hω : |(2 * (a : ℝ) - 1) * ω| ≤ 2 / 3) :
--       ∀ᶠ N : ℕ in Filter.atTop, (1 / 4 : ℝ) * N ≤ ‖F a ω N‖ := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/CollatzSpectralNormalized.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/CollatzSpectralNormalized.lean#L326

-- Thm stub generated from Novelty/CollatzSpectralNormalized.lean
import Mathlib
import Definitions.hex_37.hex_7b.Def_Novelty_CollatzSpectralNormalized

/-!
# Normalized spectral transforms of the `an + 1` maps

This file develops a *corrected* spectral theory for the one-step "Collatz phase"
exponential sums.  Fix an odd multiplier `a` and consider the accelerated map

`step a n = n / 2` if `n` is even, `step a n = a * n + 1` if `n` is odd,

and the *phase ratio* `ratio a n = step a n / n`.  The cutoff transform is

`F a ω N = ∑_{n = 1}^{N} e(ω · ratio a n)`,  `e(x) = exp(2πi x)`.

The previous cycle attempted a *pointwise* smallness statement for `F a ω N`
valid for all irrational `ω`.  That is impossible: `ratio` takes only the value
`1/2` on the even branch and values `a + 1/n → a` on the odd branch, so the
normalized transform converges to an explicit trigonometric amplitude which is
close to `1` for `ω` near an integer resonance.  Here we prove exactly that.

## Main results

* `ratio_even`, `ratio_odd` — the even/odd splitting of the phase: constant `1/2`
  on evens, `a + 1/n` on odds.
* `F_even_odd_split` — the exact finite decomposition of `F a ω N` into a purely
  constant even contribution and a modulated odd contribution.
* `tendsto_F_div` — **the normalization theorem**:
  `F a ω N / N → (e(ω/2) + e(aω))/2 =: limitAmp a ω` for every real `ω`.
* `norm_limitAmp` — `‖limitAmp a ω‖ = |cos(π (a - 1/2) ω)|`.
* `limitAmp_eq_zero_iff` — the resonance ("spectral gap") set is exactly
  `{ω : (2a - 1) ω is an odd integer}`.
* `tendsto_F_div_of_resonance` — genuine `o(N)` cancellation at resonances.
* `eventually_norm_F_ge` — no cancellation off resonance: `‖F a ω N‖ ≥ c N`.
* `peak_near_zero` — continuity near frequency `0` forces `‖F a ω N‖ ≳ N/4`,
  which refutes any global pointwise decay statement.
* `discriminator_one_fifth` — at `ω = 1/5` the `3n+1` map has a spectral gap
  while the `5n+1` and `7n+1` maps do not: a genuine arithmetic discriminator.
* `meanSquare_limitAmp` — the mean square of the amplitude over a full period
  equals `1/2` for **every** `a`: `L²`-averaging cannot discriminate, only the
  location of the resonance set can.
-/

open CollatzSpectral

open Filter Complex
open scoped Real Topology

/-! ## The character `e(x) = exp(2π i x)` -/








/-! ## The maps and their phase ratios -/





/-! ## The cutoff transform -/







/-! ## Convergence of the normalized transform -/







/-! ## The amplitude: modulus, resonances, and the discriminator -/

theorem CollatzSpectral.peak_near_zero(a : ℕ) (ω : ℝ) (hω : |(2 * (a : ℝ) - 1) * ω| ≤ 2 / 3) :
    ∀ᶠ N : ℕ in Filter.atTop, (1 / 4 : ℝ) * N ≤ ‖F a ω N‖ := by sorry
