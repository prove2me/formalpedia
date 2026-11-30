-- Prove2me | Theorems.hex_f4.hex_09.Thm_ColomboGeneralK2_finRotate_symm_zero_eq_last
-- name    : ColomboGeneralK2.finRotate_symm_zero_eq_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:59.102415+00:00
-- url     : https://prove2.me/theorems/f4093c5e-8238-54ad-87ea-63d18658fd84
-- title:
--   Colombo General K2: fin Rotate symm zero eq last
-- statement:
--   The Colombo General K2 construction uses the fin Rotate symm zero eq last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L267-L270
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L267-L270

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.finRotate_symm_zero_eq_last (n : Nat) :
    (finRotate (n + 1)).symm 0 = Fin.last n := by sorry
