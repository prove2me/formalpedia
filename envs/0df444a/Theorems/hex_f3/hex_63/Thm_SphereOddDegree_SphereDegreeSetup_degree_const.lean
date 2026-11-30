-- Prove2me | Theorems.hex_f3.hex_63.Thm_SphereOddDegree_SphereDegreeSetup_degree_const
-- name    : SphereOddDegree.SphereDegreeSetup.degree_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:53:44.024512+00:00
-- url     : https://prove2.me/theorems/f363713d-2b0e-5bd3-99d8-8f283ba97b6a
-- title:
--   Sphere Degree Setup: degree const
-- statement:
--   The degree of a one-point map is `0` (`n ≥ 1`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L127-L129
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L127-L129

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_36.hex_8e.Thm_SphereOddDegree_SphereOrientation_degree_const

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degree_const {n : ℕ} (hn : 1 ≤ n) (c : Sphere n) :
    S.degree hn (ContinuousMap.const (Sphere n) c) = 0 := by sorry
