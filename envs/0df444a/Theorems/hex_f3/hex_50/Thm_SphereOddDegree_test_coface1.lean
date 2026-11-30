-- Prove2me | Theorems.hex_f3.hex_50.Thm_SphereOddDegree_test_coface1
-- name    : SphereOddDegree.test_coface1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:05:24.763763+00:00
-- url     : https://prove2.me/theorems/f3500265-1da7-5bb0-88c8-bd40e6921d10
-- title:
--   Sphere Odd Degree: test coface1
-- statement:
--   The Sphere Odd Degree construction uses the test coface1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L29-L31
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L29-L31

import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
variable {X : TopCat.{0}}

theorem SphereOddDegree.test_coface1 (x : Delta 0) : cofaceTop 0 1 x = ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩ := by sorry
