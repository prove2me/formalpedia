-- Prove2me | Theorems.hex_df.hex_5a.Thm_SphereOddDegree_inducedOnRP_antipodal
-- name    : SphereOddDegree.inducedOnRP_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:31.693762+00:00
-- url     : https://prove2.me/theorems/df5afe3e-af86-5c70-83b8-4299864aedfd
-- title:
--   Sphere Odd Degree: induced On RP antipodal
-- statement:
--   The descent of the antipodal map is the identity on `RP n`: the nontrivial
--   deck transformation `antipodal n` becomes trivial after passing to the quotient,
--   since `proj n (-x) = proj n x`. This is the descent counterpart of
--   `proj_comp_antipodal`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L328-L333
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L328-L333

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_55.hex_81.Thm_SphereOddDegree_isOddMap_antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_antipodal (n : ℕ) :
    inducedOnRP (antipodal n) (isOddMap_antipodal n) = ContinuousMap.id (RP n) := by sorry
