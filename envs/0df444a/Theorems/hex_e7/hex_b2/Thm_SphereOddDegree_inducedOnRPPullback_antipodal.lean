-- Prove2me | Theorems.hex_e7.hex_b2.Thm_SphereOddDegree_inducedOnRPPullback_antipodal
-- name    : SphereOddDegree.inducedOnRPPullback_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:38:04.392136+00:00
-- url     : https://prove2.me/theorems/e7b28f6b-23f3-537b-9cf5-611b65f4d89f
-- title:
--   Sphere Odd Degree: induced On RPPullback antipodal
-- statement:
--   The pullback of the descended antipodal map is the identity on
--   `H^k(RP n; F₂)`, since the antipodal map descends to the identity on `RP n`
--   (`inducedOnRP_antipodal`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L160-L164
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L160-L164

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Theorems.hex_55.hex_81.Thm_SphereOddDegree_isOddMap_antipodal

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.inducedOnRPPullback_antipodal (n k : ℕ) :
    inducedOnRPPullback (antipodal n) (isOddMap_antipodal n) k = 𝟙 (rpCohomology n k) := by sorry
