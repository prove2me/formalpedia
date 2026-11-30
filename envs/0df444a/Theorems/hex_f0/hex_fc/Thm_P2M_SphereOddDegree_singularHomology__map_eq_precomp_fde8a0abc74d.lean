-- Prove2me | Theorems.hex_f0.hex_fc.Thm_P2M_SphereOddDegree_singularHomology__map_eq_precomp_fde8a0abc74d
-- name    : P2M_SphereOddDegree_singularHomology__map_eq_precomp_fde8a0abc74d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:23:59.662912+00:00
-- url     : https://prove2.me/theorems/f0fc2692-33d7-5e1a-b1b7-ecfaabb383ee
-- title:
--   P2 M Sphere Odd Degree singular Homology  map eq precomp fde8a0abc74d: P2 M Sphere Odd Degree singular Homology  map eq precomp fde8a0abc74d
-- statement:
--   **Homology naturality (precomposition).** If the singular chain maps of
--   `f, g : Y ⟶ Z` are chain-homotopic, then for any `h : X ⟶ Y` the induced maps of
--   `h ≫ f` and `h ≫ g` on the `n`-th integral singular homology are equal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvarianceWrappers.lean#L45-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvarianceWrappers.lean#L45-L48

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
variable {X Y Z : TopCat.{0}}

theorem P2M_SphereOddDegree_singularHomology__map_eq_precomp_fde8a0abc74d (h : X ⟶ Y) {f g : Y ⟶ Z}
    (H : Homotopy (singularChainℤ.map f) (singularChainℤ.map g)) (n : ℕ) :
    (singularHomologyℤ n).map (h ≫ f) = (singularHomologyℤ n).map (h ≫ g) := by sorry

alias «SphereOddDegree».«singularHomologyℤ_map_eq_precomp» := P2M_SphereOddDegree_singularHomology__map_eq_precomp_fde8a0abc74d
