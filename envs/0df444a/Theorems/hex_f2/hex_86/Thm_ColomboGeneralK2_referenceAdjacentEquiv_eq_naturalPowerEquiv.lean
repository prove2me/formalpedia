-- Prove2me | Theorems.hex_f2.hex_86.Thm_ColomboGeneralK2_referenceAdjacentEquiv_eq_naturalPowerEquiv
-- name    : ColomboGeneralK2.referenceAdjacentEquiv_eq_naturalPowerEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:23:06.459718+00:00
-- url     : https://prove2.me/theorems/f2863164-2442-5dba-b97c-9eb891520741
-- title:
--   Colombo General K2: reference Adjacent Equiv eq natural Power Equiv
-- statement:
--   The reference adjacent-pair listing is exactly natural concatenation.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L390-L418
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L390-L418

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.referenceAdjacentEquiv_eq_naturalPowerEquiv (m : Nat) :
    referenceAdjacentEquiv m = naturalPowerEquiv m := by sorry
