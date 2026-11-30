-- Prove2me | Theorems.hex_b7.hex_b3.Thm_PosetFlow_ChainFrom_concat_restrict
-- name    : PosetFlow.ChainFrom.concat_restrict
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T10:48:57.212142+00:00
-- url     : https://prove2.me/theorems/b7b38eeb-e67a-4567-9248-a49ba8234b6e
-- title:
--   A chain through `y` is the concatenation of its two segments at `y`.
-- statement:
--   A chain through `y` is the concatenation of its two segments at `y`.
--
--   ```lean
--   theorem PosetFlow.ChainFrom.concat_restrict(E : ChainFrom x z) (hy : y ∈ E.carrier) :
--       concat (restrictLeft E hy) (restrictRight E hy) = E := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Algebra/PosetFlow/ChainPoset.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Algebra/PosetFlow/ChainPoset.lean#L222

-- Thm stub generated from Algebra/PosetFlow/ChainPoset.lean
import Mathlib
import Definitions.hex_84.hex_e0.Def_Algebra_PosetFlow_ChainPoset
import Definitions.hex_07.hex_53.Def_Algebra_PosetFlow_OrderComplexEuler

/-!
# The refinement poset of strictly increasing chains of a poset

This file formalises the combinatorial core of the *chain replacement of a poset
flow*.  For a poset `P` and `x y : P`, the paper considers the poset of strictly
increasing chains from `x` to `y`, ordered by refinement, and takes its simplicial
nerve as the space of execution paths from `x` to `y` of the replacement flow.

Here a chain from `x` to `y` is recorded by its underlying finite set
(`PosetFlow.ChainFrom x y`): a finite, totally ordered subset of `P` containing `x`
and `y` and contained in the interval `[x, y]`.  Refinement is inclusion of
carriers.  We prove:

* `PosetFlow.ChainFrom.bot_le` : the chain `{x, y}` is the least element, so the
  refinement poset is a cone.  This is why the chain replacement of a poset flow is
  a *replacement*: its path spaces are contractible.
* `PosetFlow.alternatingSum_chainFrom_eq_zero` : the Euler-characteristic shadow of
  that contractibility, obtained from `OrderComplexEuler`.
* `PosetFlow.ChainFrom.concat` and `PosetFlow.ChainFrom.concat_assoc` : the
  composition law of the chain replacement (a poset-enriched semicategory
  structure), which is monotone in each variable.
* `PosetFlow.chainSplitOrderIso` : the *unique factorisation* of a chain through an
  intermediate point, as an order isomorphism
  `{E : ChainFrom x z // y ∈ E} ≃o ChainFrom x y × ChainFrom y z`.  This is the
  combinatorial statement which, at the level of flows, says that concatenation
  identifies path spaces of composites.
-/

open PosetFlow

open Finset

variable {P : Type*} [PartialOrder P] [DecidableEq P] [DecidableLE P]


open ChainFrom

variable {x y z w : P}

theorem PosetFlow.ChainFrom.concat_restrict(E : ChainFrom x z) (hy : y ∈ E.carrier) :
    concat (restrictLeft E hy) (restrictRight E hy) = E := by sorry
