-- Prove2me | Theorems.hex_3b.hex_8e.Thm_ShuffleOfSeries_shuffleSeries_assoc
-- name    : ShuffleOfSeries.shuffleSeries_assoc
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T16:31:14.875763+00:00
-- url     : https://prove2.me/theorems/3b8ea97e-e6e5-48b9-a83e-94f04b1685e9
-- title:
--   The shuffle product of series is associative, a direct consequence of the
-- statement:
--   **The shuffle product of series is associative**, a direct consequence of the
--   coassociativity `unsh_coassoc` of the unshuffle coproduct.
--
--   ```lean
--   theorem ShuffleOfSeries.shuffleSeries_assoc(f g h : List X → K) :
--       shuffleSeries (shuffleSeries f g) h = shuffleSeries f (shuffleSeries g h) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/ShuffleOfSeries.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/ShuffleOfSeries.lean#L116

-- Thm stub generated from Novelty/ShuffleOfSeries.lean
import Mathlib
import Definitions.hex_7d.hex_d2.Def_Novelty_FreeMonoidCharacters
import Definitions.hex_4a.hex_17.Def_Novelty_RepresentativeFunctions
import Definitions.hex_5d.hex_a6.Def_Novelty_ShuffleOfSeries
/-
# The shuffle product of series and rationality

The shuffle product of two noncommutative series is defined coefficientwise through the
unshuffle coproduct:

`(S ⧢ T | w) = Σ_{(u,v) ∈ Δ_⧢(w)} (S|u) (T|v)`.

This file proves:

* `shuffleSeries_delta` : the shuffle product of series extends the shuffle product of
  words — the shuffle of the two "Dirac" series at `u` and `v` is the series whose
  coefficient at `w` is the multiplicity of `w` in `u ⧢ v`.  This is exactly the duality
  `count_shuf_eq_count_unsh` of `Novelty.FreeMonoidUnshuffle` in action.
* `shuffleSeries_comm` : the shuffle product of series is commutative (from the
  cocommutativity of the unshuffle coproduct).
* `shuffleSeries_counit_left`, `shuffleSeries_assoc` : the counit is a unit and the
  product is associative (from coassociativity `unsh_coassoc`), so the series form a
  commutative monoid for the shuffle product.
* `isRepresentative_shuffleSeries` : **the shuffle product of two representative
  functions is representative** — the rational (Kleene–Schützenberger) series form a
  subalgebra for the shuffle product as well as for the Hadamard product.  The proof is a
  direct consequence of the bialgebra axiom `unsh_append`: the factorization of `S ⧢ T` is
  obtained by shuffling the factorizations of `S` and of `T`.
-/

open ShuffleOfSeries

open RepresentativeFunctions FreeMonoidShuffle

variable {X K : Type*} [Field K]

/-! ## Auxiliary sum manipulations -/




/-! ## The shuffle product of series -/





/-! ## Associativity, from coassociativity of the unshuffle coproduct -/

theorem ShuffleOfSeries.shuffleSeries_assoc(f g h : List X → K) :
    shuffleSeries (shuffleSeries f g) h = shuffleSeries f (shuffleSeries g h) := by sorry
