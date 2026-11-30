-- Prove2me | Theorems.hex_f9.hex_0f.Thm_SphereOddDegree_inducedOnRP_mapsTo_fiber
-- name    : SphereOddDegree.inducedOnRP_mapsTo_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:48:26.183186+00:00
-- url     : https://prove2.me/theorems/f90f9eff-b4b2-52a0-ba21-c86d1cc8e005
-- title:
--   Sphere Odd Degree: induced On RP maps To fiber
-- statement:
--   The descended map respects fibers: the odd map `f` carries the fiber over `q`
--   into the fiber over the descended image `inducedOnRP f hf q`. This is the
--   fiberwise form of the commuting square `inducedOnRP_comp_proj`, and the basic
--   input for treating `inducedOnRP f hf` as a map of the double cover by pullback.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L510-L516
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L510-L516

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_mapsTo_fiber {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (q : RP n) :
    Set.MapsTo f (proj n ⁻¹' {q}) (proj n ⁻¹' {inducedOnRP f hf q}) := by sorry
