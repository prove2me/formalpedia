-- Prove2me | Theorems.hex_ad.hex_04.Thm_SubgroupCount_card_subgroup_cyclic
-- name    : SubgroupCount.card_subgroup_cyclic
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T10:59:06.046492+00:00
-- url     : https://prove2.me/theorems/ad04e271-ddcd-4b94-af76-5a311322e666
-- title:
--   The subgroup count of a finite cyclic group is the number of divisors of its order.
-- statement:
--   **The subgroup count of a finite cyclic group is the number of divisors of its order.**
--
--   ```lean
--   theorem SubgroupCount.card_subgroup_cyclic:
--       Nat.card (Subgroup G) = (Nat.card G).divisors.card := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Algebra/SubgroupCountFiniteAbelian.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Algebra/SubgroupCountFiniteAbelian.lean#L187

-- Thm stub generated from Algebra/SubgroupCountFiniteAbelian.lean
import Mathlib
import Definitions.hex_a4.hex_8c.Def_Algebra_SubgroupCountFiniteAbelian
/-
# Counting the subgroups of a finite group

This file settles the group-theoretic half of target 1 of the previous research cycle of the
conditional Hilbert class field thread.  By
`HilbertClassFieldDescent.card_intermediateField_eq_card_subgroup`, the number of intermediate
fields of a Hilbert class field `H/K` is the number of subgroups of the class group, so the
arithmetic question "how many intermediate fields?" becomes the group-theoretic question
"how many subgroups?".  The previous cycle answered it for elementary abelian class groups
`(ℤ/p)^r` (the Galois `p`-binomial count).  Here we prove:

* `Subgroup.eq_prod_of_coprime`, `subgroupProdOrderIsoOfCoprime`,
  `card_subgroup_prod_of_coprime` : **multiplicativity**.  If `Nat.card G` and `Nat.card H` are
  coprime then every subgroup of `G × H` is a product of subgroups, the subgroup lattice of
  `G × H` is the product of the two subgroup lattices, and
  `#Subgroup (G × H) = #Subgroup G * #Subgroup H`.  (No commutativity is needed.)
* `card_subgroup_cyclic` : a finite **cyclic** group of order `n` has exactly `d(n)` subgroups,
  `d` the number-of-divisors function.
* `card_subgroup_of_sq_prime_card` : a group of order `p²` of exponent `p` (`p` prime) has
  exactly `p + 3` subgroups: `⊥`, `⊤` and the `p + 1` "lines".
* `card_subgroup_zmod_four`, `card_subgroup_kleinFour`, `card_subgroup_ne_of_order_four` :
  the falsifiable contrast announced in the previous cycle — `ℤ/4` has `3` subgroups while
  `(ℤ/2)²` has `5`, so **the number of intermediate fields of the Hilbert class field is not a
  function of the class number alone**.

Everything is stated for multiplicative groups; the additive models `ZMod n` are reached through
`Multiplicative`.
-/


open Subgroup

open SubgroupCount


/-! ## Multiplicativity over a coprime product -/


variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]










/-! ## Cyclic groups: the divisor count -/


variable {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]

theorem SubgroupCount.card_subgroup_cyclic:
    Nat.card (Subgroup G) = (Nat.card G).divisors.card := by sorry
