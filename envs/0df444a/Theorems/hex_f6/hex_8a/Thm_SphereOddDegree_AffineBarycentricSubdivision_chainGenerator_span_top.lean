-- Prove2me | Theorems.hex_f6.hex_8a.Thm_SphereOddDegree_AffineBarycentricSubdivision_chainGenerator_span_top
-- name    : SphereOddDegree.AffineBarycentricSubdivision.chainGenerator_span_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:57.245356+00:00
-- url     : https://prove2.me/theorems/f68aad92-f2eb-5e27-a9cd-fa2f9c64eaf2
-- title:
--   Affine Barycentric Subdivision: chain Generator span top
-- statement:
--   The basis generators `[σ]` span the singular chain group (it is the free
--   `R`-module on singular simplices).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L86-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L86-L99

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.chainGenerator_span_top (R : Type) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range (chainGenerator R X n)) = ⊤ := by sorry
