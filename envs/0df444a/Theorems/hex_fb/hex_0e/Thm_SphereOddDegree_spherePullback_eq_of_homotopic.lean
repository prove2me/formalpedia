-- Prove2me | Theorems.hex_fb.hex_0e.Thm_SphereOddDegree_spherePullback_eq_of_homotopic
-- name    : SphereOddDegree.spherePullback_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:18:02.391971+00:00
-- url     : https://prove2.me/theorems/fb0e8bf9-71ec-540b-ac73-a318158d146d
-- title:
--   Sphere Odd Degree: sphere Pullback eq of homotopic
-- statement:
--   **Homotopy invariance on the sphere (unconditional).** Homotopic self-maps
--   `f, g` of `S^n` induce equal pullbacks `f^* = g^*` on the mod-2 cohomology
--   `H^k(S^n; F₂)`.
--
--   This specializes `singularCohomologyMap_eq_of_homotopic_continuousMap` to the
--   sphere pullback `spherePullback`; it is the cohomological input the
--   top-class / degree comparison will use to replace a sphere self-map by any
--   homotopic representative.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L174-L179
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L174-L179

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.spherePullback_eq_of_homotopic {n : ℕ}
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) (k : ℕ) :
    spherePullback f k = spherePullback g k := by sorry
