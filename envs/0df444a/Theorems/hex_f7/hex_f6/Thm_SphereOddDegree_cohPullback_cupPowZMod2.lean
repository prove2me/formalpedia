-- Prove2me | Theorems.hex_f7.hex_f6.Thm_SphereOddDegree_cohPullback_cupPowZMod2
-- name    : SphereOddDegree.cohPullback_cupPowZMod2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:32:03.947625+00:00
-- url     : https://prove2.me/theorems/f7f68692-25b5-5b4c-9a6c-ad42a3e61064
-- title:
--   Sphere Odd Degree: coh Pullback cup Pow ZMod2
-- statement:
--   **Naturality of cup powers.** `f^*(a^n) = (f^* a)^n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L617-L627
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L617-L627

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem SphereOddDegree.cohPullback_cupPowZMod2 {X Y : TopCat.{0}} (f : X ⟶ Y) (a : cohomologyZMod2 Y 1) (n : ℕ) :
    (cohPullback f n).hom (cupPowZMod2 a n) = cupPowZMod2 ((cohPullback f 1).hom a) n := by sorry
