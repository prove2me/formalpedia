-- Prove2me | Theorems.hex_8e.hex_02.Thm_AlmostLossless_filter_eq_singleton_of_unique
-- name    : AlmostLossless.filter_eq_singleton_of_unique
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T23:07:29.659903+00:00
-- url     : https://prove2.me/theorems/8e029db2-4d6e-4c7f-aaf9-073a22e03ecc
-- title:
--   If `x` is in the (duplicate-free) codebook and nothing else in the codebook
-- statement:
--   If `x` is in the (duplicate-free) codebook and nothing else in the codebook
--   shares its hash, the scan returns exactly `[x]`.
--
--   ```lean
--   theorem AlmostLossless.filter_eq_singleton_of_unique{h : α → Fin M} {l : List α} {x : α}
--       (hnd : l.Nodup) (hx : x ∈ l) (huniq : ∀ y ∈ l, h y = h x → y = x) :
--       l.filter (fun z => decide (h z = h x)) = [x] := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Bridges/AlmostLosslessRandomCoding.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Bridges/AlmostLosslessRandomCoding.lean#L235

-- Thm stub generated from Bridges/AlmostLosslessRandomCoding.lean
import Mathlib
import Definitions.hex_8f.hex_67.Def_Bridges_AlmostLosslessCompression
import Definitions.hex_0c.hex_31.Def_Bridges_AlmostLosslessRandomCoding
/-
Copyright (c) 2025 Non-Archimedean Information Theory Project. All rights reserved.

# Almost-Lossless Compression II: Random Coding with a Certified Decoder

## Bridge: Universal hashing (algebra) ↔ Shannon random coding (probability)
##         ↔ Verified algorithmics (exact decoder cost)

Shannon's random-coding argument is usually stated with an *unbounded* random
codebook and an existential (non-constructive) decoder.  Here everything is
finite, explicit and cost-instrumented:

* the "random codebook" is a **2-universal hash family** `H : Fin K → α → Fin M`
  (`Universal2`), so the randomness is a single key `k ∈ Fin K`;
* the decoder `decodeList` scans an explicit codebook list `l` and answers
  `some x` **only** when the match is unique;
* the scan is instrumented (`scanCost`) so the decoding cost is *proved*, not
  estimated: exactly `l.length` hash evaluations per query.

Main results:

* `sum_collision_mass_le` — the averaging (first-moment) identity behind random
  coding, in the exact form `M · Σₖ P(collision) ≤ K · |S| · P(A)`;
* `exists_good_key` — derandomized existence of a single good key;
* `decodeList_eq_some_of_unique`, `not_silentError_of_mem` — the decoder never
  corrupts a codebook symbol silently;
* `exists_almost_lossless_scheme` — **the deliverable**: a key `k` such that the
  scheme fails with probability `≤ δ + |S|/M`, corrupts silently with
  probability `≤ |S|/M`, and costs exactly `|S|` steps per decode;
* `converse_flat_source` — the matching converse, giving a rate gap independent
  of the source size.

## Impact: almost_lossless_achievability, certified_decoder_cost
-/


open Finset BigOperators NonArchInfoTheory

open AlmostLossless

/-! ## Section 1: Universal hash families and collisions -/


variable {α : Type*} [Fintype α] [DecidableEq α] {K M : ℕ}








/-! ## Section 2: The first-moment (random coding) bound -/




/-! ## Section 3: The cost-instrumented decoder -/


variable {α : Type*} {M : ℕ}

theorem AlmostLossless.filter_eq_singleton_of_unique{h : α → Fin M} {l : List α} {x : α}
    (hnd : l.Nodup) (hx : x ∈ l) (huniq : ∀ y ∈ l, h y = h x → y = x) :
    l.filter (fun z => decide (h z = h x)) = [x] := by sorry
