-- Prove2me | Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext
-- name    : SphereOddDegree.RP.funext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:25.935768+00:00
-- url     : https://prove2.me/theorems/efc87482-dd5f-5651-bf65-e26a73673507
-- title:
--   RP: funext
-- statement:
--   Extensionality for functions out of `RP n`: two functions agree if they
--   agree after precomposition with `proj n` (i.e. on all representatives).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L161-L163
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L161-L163

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.RP.funext {n : ℕ} {β : Sort*} {f g : RP n → β}
    (h : ∀ x : Sphere n, f (proj n x) = g (proj n x)) : f = g := by sorry
