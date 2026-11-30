-- Prove2me | Theorems.hex_ff.hex_63.Thm_SphereOddDegree_IsOddMap_apply_neg
-- name    : SphereOddDegree.IsOddMap.apply_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:08.189053+00:00
-- url     : https://prove2.me/theorems/ff639ed0-fd76-412f-be41-4e8e710effeb
-- title:
--   Is Odd Map: apply neg
-- statement:
--   Pointwise rewrite for an odd map on a negated argument: `f (-x) = - f x`.
--   This is the defining property `IsOddMap`, repackaged for dot notation so that
--   `rw [hf.apply_neg]` is available at use sites.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L116-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L116-L119

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.IsOddMap.apply_neg
    {n : ℕ} {f : C(Sphere n, Sphere n)} (hf : IsOddMap f) (x : Sphere n) :
    f (-x) = - f x := by sorry
