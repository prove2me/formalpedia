-- Prove2me | Theorems.hex_e2.hex_87.Thm_SphereOddDegree_antipodal_ne_self
-- name    : SphereOddDegree.antipodal_ne_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:05:29.273121+00:00
-- url     : https://prove2.me/theorems/e2878290-93b0-42be-98d0-270ffba9de0e
-- title:
--   Sphere Odd Degree: antipodal ne self
-- statement:
--   The antipodal map is fixed-point free on the sphere: `-x ≠ x`.
--
--   This is the canonical fixed-point-free fact and the sphere-level API (it does
--   not mention the projective quotient), so it lives here next to the antipodal map
--   rather than in the covering-space file. The reversed orientation `x ≠ -x` is
--   `ne_neg_self`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L38-L39
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L38-L39

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.antipodal_ne_self {n : ℕ} (x : Sphere n) : -x ≠ x := by sorry
