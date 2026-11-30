-- Prove2me | Theorems.hex_ed.hex_d9.Thm_PermanentRollout_homogeneousMapFinSuccFirstPivotPlaneMap_coordinate_succ
-- name    : PermanentRollout.homogeneousMapFinSuccFirstPivotPlaneMap_coordinate_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:35.41423+00:00
-- url     : https://prove2.me/theorems/edd95390-c322-4684-9219-13841e9602e5
-- title:
--   PermanentRollout.homogeneousMapFinSuccFirstPivotPlaneMap_coordinate_succ
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped nonZeroDivisors Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators
open scoped BigOperators
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators
open scoped BigOperators

theorem PermanentRollout.homogeneousMapFinSuccFirstPivotPlaneMap_coordinate_succ
    {n : ℕ} (c : Fin (n + 1) → ℂ) (i : Fin n) :
    linearCoordinatePolynomial
      (homogeneousMapFinSuccFirstPivotPlaneMap c) i.succ =
      MvPolynomial.X i := by sorry
