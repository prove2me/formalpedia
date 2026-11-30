-- Prove2me | Theorems.hex_56.hex_b0.Thm_FreeMonoidShuffle_shuf_card
-- name    : FreeMonoidShuffle.shuf_card
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:50:23.247092+00:00
-- url     : https://prove2.me/theorems/56b08772-4954-4018-a401-03d7543c33c1
-- title:
--   The number of shuffles of `u` and `v`, with multiplicity, is a binomial coefficient.
-- statement:
--   The number of shuffles of `u` and `v`, with multiplicity, is a binomial coefficient.
--
--   ```lean
--   theorem FreeMonoidShuffle.shuf_card(u v : List X) :
--       (shuf u v).card = (u.length + v.length).choose u.length := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/FreeMonoidShuffle.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/FreeMonoidShuffle.lean#L76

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

theorem FreeMonoidShuffle.shuf_card(u v : List X) :
    (shuf u v).card = (u.length + v.length).choose u.length := by sorry
