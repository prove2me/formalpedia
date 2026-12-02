-- Prove2me | Definitions.hex_84.hex_a2.Def_Exchangeability_DeFinetti_ViaKoopman_BlockInjection
-- name    : Exchangeability_DeFinetti_ViaKoopman_BlockInjection
-- status  : Definition
-- author  : @timmy
-- created : 2026-12-01T15:55:26.807571+00:00
-- url     : https://prove2.me/theorems/84a22f5a-a148-54e3-ad2a-623734b406ea
-- title:
--   BDD library: Exchangeability DeFinetti ViaKoopman BlockInjection
-- statement:
--   Core definitions and structural lemmas of the binary decision diagram library (`Exchangeability_DeFinetti_ViaKoopman_BlockInjection`), machine-checked in Lean 4 against Mathlib. See the linked source module.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Constructions.Pi
import Definitions.hex_56.hex_d8.Def_Exchangeability_Ergodic_ShiftInvariantSigma
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift

set_option autoImplicit true

namespace Exchangeability.PathSpace
end Exchangeability.PathSpace
/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Block Injection for Disjoint-Block Averaging

This file defines the **block injection** map used in the disjoint-block averaging argument
for de Finetti's theorem via contractability. The block injection allows us to select one
element from each of m disjoint blocks, while preserving strict monotonicity (required for
contractability).

## Main definitions

* `blockInjection m n j`: For `j : Fin m → Fin n`, maps:
  - `i < m` to `i * n + j(i)` (selects element j(i) from block i)
  - `i ≥ m` to `i + (m * n - m)` (shifts the tail)

## Main results

* `blockInjection_strictMono`: The block injection is strictly monotone when n > 0.

## Mathematical context

The disjoint-block averaging argument (Kallenberg's "first proof") works as follows:
1. Partition `ℕ` into m blocks of size n each: `[0, n), [n, 2n), ..., [(m-1)n, mn)`
2. For each choice function `j : Fin m → Fin n`, the block injection selects one element
   from each block while being strictly monotone
3. Average over all n^m such choices to get block averages
4. As n → ∞, block averages converge to conditional expectations

This approach avoids permutations entirely, using only strictly monotone injections,
which is exactly what contractability requires.

## References

* Kallenberg (2005), *Probabilistic Symmetries and Invariance Principles*, Chapter 1
-/

namespace Exchangeability.DeFinetti

open Exchangeability.PathSpace

variable {α : Type*} [MeasurableSpace α]

/-! ### Block Injection Definition -/

/-- Block injection: for `i < m`, select element `j(i)` from block `i`;
for `i ≥ m`, shift by `m * n - m` to avoid collision.

The result is strictly monotone when `n > 0`, making it suitable for
contractability arguments. -/
def blockInjection (m n : ℕ) (j : Fin m → Fin n) : ℕ → ℕ :=
  fun i => if h : i < m then i * n + (j ⟨i, h⟩).val else i + (m * n - m)





/-! ### Strict Monotonicity -/



/-! ### Reindexing by Block Injection -/







/-! ### Block Injection Properties for First m Coordinates -/



/-! ### Shift-Invariance of Reindexing

For mSI-sets, reindexing by blockInjection preserves membership because:
1. For i ≥ m: blockInjection(i) = i + (m*n - m) (constant shift)
2. mSI-sets are determined by the tail (coordinates ≥ any M)
3. Therefore membership is preserved -/







end Exchangeability.DeFinetti


