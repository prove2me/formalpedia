-- Prove2me | Theorems.hex_d1.hex_51.Thm_CollatzSpectral_F_even_odd_split
-- name    : CollatzSpectral.F_even_odd_split
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:22:11.513988+00:00
-- url     : https://prove2.me/theorems/d1510dcc-b615-4623-b7ca-43f4328b575a
-- title:
--   Exact even/odd decomposition of the cutoff transform: the even branch
-- statement:
--   **Exact even/odd decomposition** of the cutoff transform: the even branch
--   contributes the constant phase `e(ω/2)` with multiplicity `⌊N/2⌋`, while the odd
--   branch contributes `e(aω)` times a sum of slowly varying phases `e(ω/n)`.
--
--   ```lean
--   theorem CollatzSpectral.F_even_odd_split(a : ℕ) (ω : ℝ) (N : ℕ) :
--       F a ω N = (N / 2 : ℕ) * E (ω / 2)
--         + E ((a : ℝ) * ω) * ∑ k ∈ (Finset.range N).filter (fun k => k % 2 = 0),
--             E (ω / (k + 1)) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/CollatzSpectralNormalized.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/CollatzSpectralNormalized.lean#L148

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

theorem CollatzSpectral.F_even_odd_split(a : ℕ) (ω : ℝ) (N : ℕ) :
    F a ω N = (N / 2 : ℕ) * E (ω / 2)
      + E ((a : ℝ) * ω) * ∑ k ∈ (Finset.range N).filter (fun k => k % 2 = 0),
          E (ω / (k + 1)) := by sorry
