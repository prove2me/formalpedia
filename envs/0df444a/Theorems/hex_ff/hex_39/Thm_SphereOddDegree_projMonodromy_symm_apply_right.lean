-- Prove2me | Theorems.hex_ff.hex_39.Thm_SphereOddDegree_projMonodromy_symm_apply_right
-- name    : SphereOddDegree.projMonodromy_symm_apply_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:54:56.408764+00:00
-- url     : https://prove2.me/theorems/ff393bd7-6c27-5c8e-8fb4-d6d9ce99d4bc
-- title:
--   Sphere Odd Degree: proj Monodromy symm apply right
-- statement:
--   The reverse path cancels the monodromy on the right.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L240-L244
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L240-L244

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.projMonodromy_symm_apply_right (n : ℕ) {x y : RP n}
    (γ : Path.Homotopic.Quotient x y) (e : proj n ⁻¹' {y}) :
    projMonodromy n γ (projMonodromy n γ.symm e) = e := by sorry
