-- Prove2me | Theorems.hex_1e.hex_17.Thm_FreeMonoidShuffle_shuf_assoc
-- name    : FreeMonoidShuffle.shuf_assoc
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:51:00.597382+00:00
-- url     : https://prove2.me/theorems/1e1703dd-8fcd-4aa6-ad7f-a0d894a12d28
-- title:
--   Associativity of the shuffle product: `(u ⧢ v) ⧢ w = u ⧢ (v ⧢ w)`.
-- statement:
--   **Associativity of the shuffle product**: `(u ⧢ v) ⧢ w = u ⧢ (v ⧢ w)`.
--
--   ```lean
--   theorem FreeMonoidShuffle.shuf_assoc(u v w : List X) : bindShuf (shuf u v) w = bindShuf (shuf v w) u := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/FreeMonoidShuffle.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/FreeMonoidShuffle.lean#L123

-- Thm stub generated from Novelty/FreeMonoidShuffle.lean
import Mathlib
import Definitions.hex_7d.hex_44.Def_Novelty_FreeMonoidShuffle
/-
# Shuffle products on a free monoid

This file develops, from scratch, the combinatorial core of the shuffle product on the
free monoid `List X = X*` over an alphabet `X`, in the multiset ("with multiplicities")
formulation.  This is the basic layer underlying the bialgebras of representative
functions on free monoids: the shuffle product `⧢`, the unshuffle (deconcatenation-dual)
coproduct, and their duality.

Main results:

* `shuf` : the multiset of shuffles of two words, defined by the classical recursion.
* `shuf_comm`, `shuf_assoc`, `shuf_nil_left/right` : `(Multiset (List X), shuf)` is a
  commutative monoid-like structure (associativity is stated through `bindShuf`, the
  bilinear extension of `shuf`).
* `shuf_card` : `|u ⧢ v| = C(|u|+|v|, |u|)`.
* `shuf_length_mem` : shuffles are length graded.
-/

open FreeMonoidShuffle

variable {X : Type*}

/-! ## The shuffle product of two words -/








/-! ## The bilinear extension of the shuffle product -/

theorem FreeMonoidShuffle.shuf_assoc(u v w : List X) : bindShuf (shuf u v) w = bindShuf (shuf v w) u := by sorry
