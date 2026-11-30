-- Prove2me | Theorems.hex_e8.hex_6a.Thm_SphereOddDegree_degreePos_id
-- name    : SphereOddDegree.degreePos_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:46.792202+00:00
-- url     : https://prove2.me/theorems/e86aa268-988e-562f-bd59-3be2ef9e8879
-- title:
--   Sphere Odd Degree: degree Pos id
-- statement:
--   The degree of the identity map is `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L46-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L46-L48

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreePos_id (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n) :
    degreePos o hn (ContinuousMap.id (Sphere n)) = 1 := by sorry
