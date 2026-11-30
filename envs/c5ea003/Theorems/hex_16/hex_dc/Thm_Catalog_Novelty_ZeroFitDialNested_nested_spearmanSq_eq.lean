-- Prove2me | Theorems.hex_16.hex_dc.Thm_Catalog_Novelty_ZeroFitDialNested_nested_spearmanSq_eq
-- name    : Catalog.Novelty.ZeroFitDialNested.nested_spearmanSq_eq
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:18:04.854061+00:00
-- url     : https://prove2.me/theorems/16dc6ac2-011f-440c-8637-96dea3a7bcbb
-- title:
--   Two-sided tie-attenuation law.
-- statement:
--   **Two-sided tie-attenuation law.**  For nested profiles with `n ≥ 2` observations,
--   `ρ² = (V - T_coarse)/(V - T_fine)` with `V = (n³-n)/12`.
--
--   ```lean
--   theorem Catalog.Novelty.ZeroFitDialNested.nested_spearmanSq_eq(L : List (List ℕ)) :
--       nestedSpearmanSq L
--         = (((L.flatten.sum : ℚ) ^ 3 - L.flatten.sum) / 12 - tieCorr (L.map List.sum)) /
--           (((L.flatten.sum : ℚ) ^ 3 - L.flatten.sum) / 12 - tieCorr L.flatten) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/ZeroFitDialNested.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/ZeroFitDialNested.lean#L119

-- Thm stub generated from Novelty/ZeroFitDialNested.lean
import Mathlib
import Definitions.hex_d3.hex_6d.Def_Novelty_ZeroFitDialNested
import Definitions.hex_2a.hex_3f.Def_Novelty_ZeroFitDialU64

/-!
# Nested tie profiles: the zero-fit dial when *both* sides are tied

Cycle 2 of the round-61 investigation.  `Novelty.ZeroFitDialU64` established the
tie-attenuation law for a tied statistic `T` measured against a tie-*refining*
response, and showed that at bitlen 64 the 2-adic tie ceiling
(`≈ 0.9258`) is far above the recorded dial (`0.648`), so tie granularity of the
zero-count statistic cannot explain the observed decline of the dial.

The natural next suspect is granularity of the **response**.  Here we prove the
two-sided law for *nested* profiles: if one variable's tie blocks refine the
other's, then

`ρ² = (V - T_coarse) / (V - T_fine)`,  where `V = (n³-n)/12`

and `T_•` are the Kendall tie corrections of the two profiles.  The one-sided law
is the special case `T_fine = 0`.

## Main results

* `spNest_eq_ssR_coarse` — the midrank collapse identity survives nesting:
  the centred cross-product of the two midrank vectors equals the *coarse*
  between-block sum of squares.
* `nested_spearmanSq_eq` — the two-sided attenuation law.
* `tieCorr_flatten_le` — refinement decreases the tie correction (superadditivity
  of `m ↦ m³ - m`), hence `nested_spearmanSq_le_one`.
* `nested_of_fine_tiefree` — the one-sided law is recovered.
* `binary_response_spearmanSq` — **exact** ceiling for a binary response with
  `j` positives and `k` negatives against a tie-free statistic:
  `ρ² = 3jk/((j+k)² - 1)`, i.e. asymptotically `ρ = √(3q(1-q))`.
* `balanced_binary_ceiling` — the balanced binary ceiling `ρ² = 3j²/(4j²-1) > 3/4`
  (`ρ → √3/2 ≈ 0.8660`).
* `u64_binary_calibration` — the recorded pooled reading `0.648` is reproduced to
  `10⁻⁴` by a binary response with base rate `16.83 %`; combined with
  `u64_binary_rate_forced`, any binary response with base rate above `25 %` is
  *excluded* by the measurement.

The scientific content is a falsifiable prediction: under the response-granularity
explanation of the dial's decline, the bitlen-64 rate variable must be
(effectively) a two-class variable with minority mass near `17 %`, and the dial can
never exceed `√3/2` regardless of bitlen.
-/

open Finset

open Catalog.Novelty.ZeroFitDialNested

open Catalog.Novelty.ZeroFitDialU64

/-! ## 1. Weighted midranks inside a coarse block -/





/-! ## 2. Nested profiles -/

theorem Catalog.Novelty.ZeroFitDialNested.nested_spearmanSq_eq(L : List (List ℕ)) :
    nestedSpearmanSq L
      = (((L.flatten.sum : ℚ) ^ 3 - L.flatten.sum) / 12 - tieCorr (L.map List.sum)) /
        (((L.flatten.sum : ℚ) ^ 3 - L.flatten.sum) / 12 - tieCorr L.flatten) := by sorry
