-- Prove2me | Theorems.hex_e0.hex_72.Thm_SphereOddDegree_projLiftPath_lifts
-- name    : SphereOddDegree.projLiftPath_lifts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:55:41.463298+00:00
-- url     : https://prove2.me/theorems/e072e3e1-c35f-4b97-81bc-03f5ab41f822
-- title:
--   Sphere Odd Degree: proj Lift Path lifts
-- statement:
--   `projLiftPath` is a lift of `γ`: composing with `proj n` recovers `γ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L161-L162
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L161-L162

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
variable (n : ℕ) (γ : C(unitInterval, RP n)) (e : Sphere n) (h : γ 0 = proj n e)

theorem SphereOddDegree.projLiftPath_lifts : proj n ∘ projLiftPath n γ e h = γ := by sorry
