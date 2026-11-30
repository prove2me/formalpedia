-- Prove2me | Theorems.hex_fe.hex_81.Thm_SphereOddDegree_topCatSphere_carrier_eq
-- name    : SphereOddDegree.topCatSphere_carrier_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:36:22.656024+00:00
-- url     : https://prove2.me/theorems/fe812a07-602f-4f3f-b0ff-2f32ee98c19a
-- title:
--   Sphere Odd Degree: top Cat Sphere carrier eq
-- statement:
--   The carrier type of `TopCat.sphere n` is *definitionally* `ULift (Sphere n)`:
--   the ambient space and the metric-sphere subtype agree exactly, and the only
--   difference is the universe-lifting `ULift` wrapper used by the `TopCat` object.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L22-L24
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/TopCatBridge.lean#L22-L24

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.topCatSphere_carrier_eq (n : ℕ) :
    (TopCat.sphere.{u} n : Type u) = ULift.{u, 0} (Sphere n) := by sorry
