-- Prove2me | Theorems.hex_e2.hex_b9.Thm_SphereOddDegree_proj_eq_iff_antipodalRel
-- name    : SphereOddDegree.proj_eq_iff_antipodalRel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:24.852671+00:00
-- url     : https://prove2.me/theorems/e2b9d393-325f-4c01-89ba-bda0266b438c
-- title:
--   Sphere Odd Degree: proj eq iff antipodal Rel
-- statement:
--   Two sphere points have the same image under `proj n` iff they are related by
--   the antipodal relation. This is `proj_eq_iff` phrased through `AntipodalRel`,
--   the form that matches the `Setoid` underlying `RP n` (and the converse to
--   `proj_eq_of_antipodalRel`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L369-L371
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L369-L371

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_eq_iff_antipodalRel {n : ℕ} {x y : Sphere n} :
    proj n x = proj n y ↔ AntipodalRel x y := by sorry
