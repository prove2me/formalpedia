-- Prove2me | Theorems.hex_f6.hex_27.Thm_SphereOddDegree_odd_iff_not_even
-- name    : SphereOddDegree.odd_iff_not_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:14.332074+00:00
-- url     : https://prove2.me/theorems/f6271ddb-be30-4cf9-8603-87cb7e0ad4cd
-- title:
--   Sphere Odd Degree: odd iff not even
-- statement:
--   An integer is odd iff it is not even (project-local re-export of
--   `Int.not_even_iff_odd`, in the `Odd ↔ ¬ Even` orientation).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L93-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L93-L94

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.odd_iff_not_even (z : ℤ) : Odd z ↔ ¬ Even z := by sorry
