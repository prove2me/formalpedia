-- Prove2me | solution 1 for AlmostLossless.blockDecode_cost
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T02:19:22.531325+00:00
-- url     : https://prove2.me/submissions/f6fcffb5-5915-4c44-8c1f-6969de65dd20

-- Sol generated from Geometry/AlmostLosslessBlock.lean
import Mathlib
import Definitions.hex_83.hex_81.Def_Geometry_AlmostLosslessBlock
import Definitions.hex_46.hex_f3.Def_Geometry_AlmostLosslessDecoder
import Theorems.hex_32.hex_e3.Thm_AlmostLossless_decode_cost
/-
# Beating the decoder-search barrier: the blocked (product) random code

Part of the research thread *Compression Beyond the Pigeonhole Bound*
(Phase B, Question 2: can random number generators help?).

The single-hash almost-lossless scheme of `Geometry.AlmostLosslessDecoder` has
optimal rate but its decoder scans the whole typical set: cost `|S|`, which is
*exponential* in the block length.  Here we remove that obstacle.

Split a string into `b` blocks over a block alphabet `β`, each block typical in
`T : Finset β`, so the global typical set is the product `T^b`, of size
`|T|^b`.  Draw one random codebook `H : Fin b × β → Fin M` and hash each block
*separately*.  Then:

* `AlmostLossless.blockDecode_cost` — the decoder costs exactly `b * |T|` hash
  comparisons, **linear** in the number of blocks, versus `|T| ^ b` for the flat
  scheme (`AlmostLossless.block_beats_flat`: `b * |T| < |T| ^ b`).
* `AlmostLossless.blockDecode_never_wrong` — no silent corruption survives the
  product construction: a decoded string is always the transmitted one.
* `AlmostLossless.blockFail_prob_le` / `AlmostLossless.blockDecode_success_prob_ge` —
  the price is only a union-bound factor `b` in the failure probability:
  `P[failure] ≤ b (|T| - 1) / M`.
-/

open AlmostLossless

open Finset

variable {β : Type*} [Fintype β] [DecidableEq β] {b M : ℕ}

/-! ## 1. The blocked scheme -/




/-! ## 2. No silent corruption, blockwise -/



/-! ## 3. Success of the blocked decoder -/



/-! ## 4. Failure probability: a union bound over the blocks -/






/-! ## 5. The complexity separation -/


  


open AlmostLossless in
omit [Fintype β] [DecidableEq β] in
theorem solution(LT : List β) (H : Fin b × β → Fin M) (c : Fin b → Fin M) :
    (blockDecode LT H c).2 = b * LT.length := by
  simp [blockDecode, decode_cost, Finset.sum_const, Finset.card_univ]
