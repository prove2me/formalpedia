-- Prove2me | Theorems.hex_f4.hex_d9.Thm_SphereOddDegree_homology_hom_ext
-- name    : SphereOddDegree.homology_hom_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:50:49.856345+00:00
-- url     : https://prove2.me/theorems/f4d9714b-d190-5234-bfca-4ad02fec9202
-- title:
--   Sphere Odd Degree: homology hom ext
-- statement:
--   Extensionality for maps out of `Hₙ(X; F₂)`: since `homologyπ` is an
--   epimorphism, two morphisms out of homology agree once they agree after
--   precomposition with `homologyπ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L81-L85
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L81-L85

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.homology_hom_ext {X : TopCat.{0}} {n : ℕ} {Z : ModuleCat.{0} (ZMod 2)}
    {f g : homologyZMod2 X n ⟶ Z}
    (h : (chainCxZMod2 X).homologyπ n ≫ f = (chainCxZMod2 X).homologyπ n ≫ g) :
    f = g := by sorry
