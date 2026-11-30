-- Prove2me | Theorems.hex_62.hex_e4.Thm_Catalog_Novelty_ZeroFitDialTruncation_capped_tieCorr
-- name    : Catalog.Novelty.ZeroFitDialTruncation.capped_tieCorr
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:19:36.442302+00:00
-- url     : https://prove2.me/theorems/62e445c4-4a9d-4b92-825a-4b0d74c4c5fa
-- title:
--   Capped tieCorr
-- statement:
--   Formal statement of `Catalog.Novelty.ZeroFitDialTruncation.capped_tieCorr` from the Aether Catalog (Novelty). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem Catalog.Novelty.ZeroFitDialTruncation.capped_tieCorr: ∀ (m c : ℕ), c ≤ m →
--       12 * tieCorr (capped m c) = ((8 : ℚ) ^ m + 6 * 8 ^ (m - c)) / 7 - 2 ^ m := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/ZeroFitDialTruncation.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/ZeroFitDialTruncation.lean#L58

-- Thm stub generated from Novelty/ZeroFitDialTruncation.lean
import Mathlib
import Definitions.hex_8c.hex_77.Def_Novelty_ZeroFitDialTruncation
import Definitions.hex_2a.hex_3f.Def_Novelty_ZeroFitDialU64

/-!
# Truncated zero-count statistics cannot explain the U64 dial

Cycle 3 of the round-61 investigation.

Cycle 1 (`Novelty.ZeroFitDialU64`) showed that the *full* 2-adic tie profile has ceiling
`ρ² → 6/7`, far above the recorded `ρ² = 0.419904`, and that the ceiling is essentially
constant in the bitlen.  A natural rescue for a "the statistic is to blame" explanation is
**truncation**: real instrumentation caps the trailing-zero count at some `c`, merging all
draws with `v₂ ≥ c` (and the draw `0`) into one big block.  Since a big block destroys a lot
of rank variance, one might hope that a small cap explains the low reading.

This file computes that ceiling exactly and refutes the hope:

`ρ²(b, c) = (6/7) · (8^b − 8^{b−c}) / (8^b − 2^b)`  (`capped_spearmanSq`)

which is **increasing in the cap** and bounded below by `3/4` for every cap `c ≥ 1`
(`capped_ge_three_quarters`).  Since the recorded pooled reading is `ρ² = 0.419904 < 3/4`,
*no* truncation of the zero-count statistic can produce it (`no_truncation_explains_u64`).

Two consistency checks fall out.  At `c = 1` the profile is the even/odd split and the
formula gives `(3/4)·2^{2b}/(2^{2b} − 1)`, matching the balanced two-class value
`3jk/((j+k)² − 1)` of `Novelty.ZeroFitDialNested`.  At `c = b` it reproduces the full
dyadic ceiling of cycle 1.

Conclusion of the three cycles: the decline of the zero-fit dial is a property of the
*response*, not of the zero-count statistic, however that statistic is quantised.
-/

open Finset

open Catalog.Novelty.ZeroFitDialTruncation

open Catalog.Novelty.ZeroFitDialU64

theorem Catalog.Novelty.ZeroFitDialTruncation.capped_tieCorr: ∀ (m c : ℕ), c ≤ m →
    12 * tieCorr (capped m c) = ((8 : ℚ) ^ m + 6 * 8 ^ (m - c)) / 7 - 2 ^ m := by sorry
