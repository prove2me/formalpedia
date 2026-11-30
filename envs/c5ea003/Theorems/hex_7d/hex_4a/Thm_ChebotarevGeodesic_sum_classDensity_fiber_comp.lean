-- Prove2me | Theorems.hex_7d.hex_4a.Thm_ChebotarevGeodesic_sum_classDensity_fiber_comp
-- name    : ChebotarevGeodesic.sum_classDensity_fiber_comp
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T15:24:58.399137+00:00
-- url     : https://prove2.me/theorems/7d4a36c4-2ca7-43bc-b21b-ef5771aef376
-- title:
--   Functoriality along a tower.
-- statement:
--   **Functoriality along a tower.**  Densities push forward compatibly through
--   `G â  H â  K`: pushing forward twice is pushing forward along the composite.
--
--   ```lean
--   theorem ChebotarevGeodesic.sum_classDensity_fiber_comp{K : Type*} [Group K] [Fintype K] [DecidableEq K]
--       [Fintype (ConjClasses K)] (f : G →* H) (f' : H →* K) (E : ConjClasses K) :
--       ∑ D ∈ ({D : ConjClasses H | ConjClasses.map f' D = E} : Finset (ConjClasses H)),
--           ∑ C ∈ ({C : ConjClasses G | ConjClasses.map f C = D} : Finset (ConjClasses G)),
--             classDensity G C
--         = ∑ C ∈ ({C : ConjClasses G | ConjClasses.map (f'.comp f) C = E} :
--             Finset (ConjClasses G)), classDensity G C := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/ChebotarevGeodesicQuotient.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/ChebotarevGeodesicQuotient.lean#L208

-- Thm stub generated from Shared/ChebotarevGeodesicQuotient.lean
import Mathlib
import Definitions.hex_c4.hex_7e.Def_Shared_ChebotarevGeodesic
/-
# Functoriality of the Chebotarev geodesic theorem under group quotients

Motivated by *"Chebotarev geodesic theorem: non-split case"*.  A Chebotarev-type statement is
attached to a finite Galois group `G` of a covering of the base (arithmetic) surface: for each
conjugacy class `C ⊆ G` one counts the primitive closed geodesics whose Frobenius class is `C`,
and the theorem asserts

  `π_C(x) = (|C|/|G|) · li(x) + O(x^{θ+ε})`.

An intermediate covering corresponds to a **surjective homomorphism** `f : G →* H`, and the
counting function of a class `D ⊆ H` is the sum of the counting functions of the `G`-classes
lying above it.  The purely arithmetic content of "the theorem for the top covering implies the
theorem for every intermediate covering" is the density identity

  `∑_{C ↦ D} |C|/|G| = |D|/|H|`,

i.e. the Chebotarev densities push forward along `ConjClasses.map f`.  This file proves that
identity from scratch (fibre counting for a surjective group homomorphism, plus the partition of
`G` into conjugacy classes) and deduces the analytic transfer statement, using the exponent
calculus of `ChebotarevGeodesic.lean`.

Main results:

* `card_filter_preimage_mul_card` : for a surjective `f : G →* H` and `S : Finset H`,
  `|f⁻¹ S| · |H| = |S| · |G|` (all fibres of `f` have the same cardinality);
* `sum_classSize_fiber` : `∑_{C ↦ D} |C| = |f⁻¹(D)|`;
* `sum_classDensity_fiber` : `∑_{C ↦ D} |C|/|G| = |D|/|H|`;
* `chebotarev_pushforward` : the Chebotarev geodesic theorem with exponent `θ` for `G` implies
  it with the *same* exponent `θ` for every quotient `H` of `G`;
* `chebotarev_pushforward_25_36` : the numerical instance of the paper;
* `chebotarev_pushforward_comp` : functoriality of the pushforward along a tower `G ↠ H ↠ K`.
-/


open Finset Filter Function

open ChebotarevGeodesic


variable {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Group H] [Fintype H] [DecidableEq H]


variable [Fintype (ConjClasses G)] [Fintype (ConjClasses H)]

theorem ChebotarevGeodesic.sum_classDensity_fiber_comp{K : Type*} [Group K] [Fintype K] [DecidableEq K]
    [Fintype (ConjClasses K)] (f : G →* H) (f' : H →* K) (E : ConjClasses K) :
    ∑ D ∈ ({D : ConjClasses H | ConjClasses.map f' D = E} : Finset (ConjClasses H)),
        ∑ C ∈ ({C : ConjClasses G | ConjClasses.map f C = D} : Finset (ConjClasses G)),
          classDensity G C
      = ∑ C ∈ ({C : ConjClasses G | ConjClasses.map (f'.comp f) C = E} :
          Finset (ConjClasses G)), classDensity G C := by sorry
