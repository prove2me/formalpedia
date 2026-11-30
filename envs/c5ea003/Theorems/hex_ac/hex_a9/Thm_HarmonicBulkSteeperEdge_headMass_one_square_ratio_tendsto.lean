-- Prove2me | Theorems.hex_ac.hex_a9.Thm_HarmonicBulkSteeperEdge_headMass_one_square_ratio_tendsto
-- name    : HarmonicBulkSteeperEdge.headMass_one_square_ratio_tendsto
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T23:44:32.138702+00:00
-- url     : https://prove2.me/theorems/aca9c5bc-894a-4ec2-8dec-bb4c7ea93e9e
-- title:
--   How slowly the harmonic dial decays.
-- statement:
--   **How slowly the harmonic dial decays.**  Squaring the truncation only *halves* the
--   harmonic head mass: `headMass 1 (n²) m / headMass 1 n m → 1/2`.  A dial that needs the
--   truncation to be squared before it drops by a factor of two is, over any bounded
--   experimental range, indistinguishable from a saturating dial — even though its limit
--   is `0`.
--
--   ```lean
--   theorem HarmonicBulkSteeperEdge.headMass_one_square_ratio_tendsto{m : ℕ} (hm : 1 ≤ m) :
--       Tendsto (fun n : ℕ => headMass 1 (n * n) m / headMass 1 n m) atTop (𝓝 (1/2)) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/HarmonicSaturationRate.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/HarmonicSaturationRate.lean#L130

-- Thm stub generated from Probability/HarmonicSaturationRate.lean
import Mathlib
import Definitions.hex_69.hex_e1.Def_Probability_HarmonicBulkSteeperEdge
/-
  # The saturation rate of the harmonic head dial

  `Probability.HarmonicBulkSteeperEdge` proves the *saturation dichotomy* for the head
  statistic of a discrete power-law kernel `k ↦ k ^ (-a)` on `{1, …, n}`: as the truncation
  `n` grows, the head mass of a fixed window `{1, …, m}` converges to a strictly positive
  limit when `a > 1` and collapses to `0` when `a ≤ 1`.  It says nothing about the *rate*
  of that collapse.

  This file supplies the rate at the harmonic exponent `a = 1`, which is the case relevant
  to the recorded `1/ℓ`-weighted dial:

  * `headMass_one_mul_log_tendsto` — `headMass 1 n m * log n → headSum 1 m = H(m)`.
    The harmonic head dial decays like `H(m) / log n`.
  * `headMass_one_lower_bound` — the non-asymptotic companion:
    `H(m) / (1 + log n) ≤ headMass 1 n m` for every `n ≥ 1`.
  * `headMass_one_ratio_tendsto_one` — consequently, for two fixed windows the *ratio* of
    head masses converges to `H(m₁)/H(m₂)`, so the dial's *shape* stabilises even though
    its level does not.

  Quantitatively this explains the recorded observation that a `1/ℓ`-weighted dial "looks
  saturated by `ℓ = 400`": a `1 / log n` decay changes by only a few percent over any
  experimentally accessible range of `n`, while being asymptotically null.  Saturation to a
  positive limit is a strictly super-harmonic phenomenon.

  The two ingredients are Mathlib's harmonic-number bounds
  `log (n+1) ≤ H_n ≤ 1 + log n` and the identification of `headSum 1 n` with `H_n`.
-/

open Filter Topology

open HarmonicBulkSteeperEdge

/-! ## The harmonic kernel is the reciprocal kernel -/



/-! ## Harmonic-number asymptotics -/





/-! ## The rate of collapse of the harmonic head dial -/

theorem HarmonicBulkSteeperEdge.headMass_one_square_ratio_tendsto{m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => headMass 1 (n * n) m / headMass 1 n m) atTop (𝓝 (1/2)) := by sorry
