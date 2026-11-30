-- Prove2me | Theorems.hex_b9.hex_06.Thm_PRNGCompression_prng_assisted_no_gain
-- name    : PRNGCompression.prng_assisted_no_gain
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T19:45:49.232549+00:00
-- url     : https://prove2.me/theorems/b906979f-c253-4c40-8b96-34d995926895
-- title:
--   No gain from "seed + patch".
-- statement:
--   **No gain from "seed + patch".**  Let `D seed p` be *any* decoder that may
--   consult a PRNG seeded with `seed` and additionally read a program `p`
--   (the program can be anything: a correction list, a residual, a second seed…).
--   If an encoder `enc` produces a `(seed, program)` pair from which every `n`-bit
--   string is recovered, then some string costs at least `n` bits in total.
--   The PRNG contributes nothing beyond the `s` bits used to name its seed.
--
--   ```lean
--   theorem PRNGCompression.prng_assisted_no_gain{n s : ℕ} (D : Bits s → List Bool → Bits n)
--       (enc : Bits n → Bits s × List Bool)
--       (hdec : ∀ x, D (enc x).1 (enc x).2 = x) :
--       ∃ x : Bits n, n ≤ s + ((enc x).2).length := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `MachineLearning/PRNGCompressionBound.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/MachineLearning/PRNGCompressionBound.lean#L143

-- Thm stub generated from MachineLearning/PRNGCompressionBound.lean
import Mathlib
import Definitions.hex_e0.hex_83.Def_MachineLearning_PRNGCompressionBound
import Definitions.hex_59.hex_94.Def_MachineLearning_PRNGCompressionCore
/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# PRNGs Cannot Beat the Pigeonhole Bound

A formal negative result for the research question *"can a pseudo-random number
generator help compress arbitrary data?"*.  The answer is **no**, and this file
proves it in several independent, quantitative ways, together with a fully
formal "demo": a concrete hybrid compressor built on top of a PRNG which
genuinely compresses every PRNG output to `s + 1` bits, while some string still
provably needs `n` bits, and the compressible strings form a `2 ^ (s+2-n)`
fraction of all strings.

## Central Idea

A PRNG is a *function* `G : seeds → streams`.  Functions do not create
information: `2 ^ s` seeds produce at most `2 ^ s` streams.  Any decompressor —
PRNG-driven or not — is just a map `List Bool → data`, so the counting bounds of
`MachineLearning.PRNGCompressionCore` apply verbatim.  A PRNG therefore only
compresses data that *was already* of low description complexity; it never
enlarges the set of `k`-bit-describable strings beyond `2 ^ (k+1)`.

## Main Definitions

* `KC D x` — description complexity of `x` relative to the decompressor `D`
  (length of the shortest program `p` with `D p = x`)
* `hybridDecoder G` — the "PRNG demo" decompressor: a `false` flag selects
  *seed mode* (run the PRNG on the following `s` bits), a `true` flag selects
  *literal mode* (copy the following `n` bits)

## Main Results

Pure PRNG (no side information):

* `prng_seed_bits_lower_bound` — a surjective PRNG needs `s ≥ n` seed bits
* `exists_unreachable_of_short_seed` — if `s < n` some string is never produced
* `prng_range_density` — the PRNG's output set covers at most a `2 ^ (s-n)`
  fraction of all `n`-bit strings

PRNG plus arbitrary side information (this kills the "seed + patch" idea):

* `prng_assisted_no_gain` — for *any* seed-indexed decoder family and *any*
  encoder, some string needs `s + |program| ≥ n` total bits

Complexity-theoretic form:

* `exists_KC_ge` — for every decompressor, some `n`-bit string has `KC ≥ n`
* `KC_compressible_count` — at most a `2 ^ (1-d)` fraction of strings have
  `KC ≤ n - d`
* `KC_postprocess_le` — running a PRNG after a decoder never *increases*
  complexity (data processing), yet the counting bound is unchanged

The demo (both sides of the coin, formally):

* `KC_hybrid_prng_output_le` — every PRNG output compresses to `s + 1` bits
* `KC_hybrid_le_succ` — nothing ever blows up: `KC ≤ n + 1` for all strings
* `prng_no_free_lunch` — yet if `s + 1 < n` there is a string with `KC ≥ n`,
  and that string is provably not a PRNG output
* `lcg_image_card_le`, `lcg_missing_count` — a concrete 4-bit-seed LCG whose
  `8`-bit outputs hit exactly `16` of the `256` values (`240` are unreachable)

## Application Keywords

pseudo-random number generator, Kolmogorov complexity, incompressibility,
pigeonhole principle, lossless compression, no free lunch, seed search
-/


open Finset

open PRNGCompression

/-! ## Seeds as bit strings -/






/-! ## A pure PRNG: no side information -/





/-! ## A PRNG with arbitrary side information -/

theorem PRNGCompression.prng_assisted_no_gain{n s : ℕ} (D : Bits s → List Bool → Bits n)
    (enc : Bits n → Bits s × List Bool)
    (hdec : ∀ x, D (enc x).1 (enc x).2 = x) :
    ∃ x : Bits n, n ≤ s + ((enc x).2).length := by sorry
