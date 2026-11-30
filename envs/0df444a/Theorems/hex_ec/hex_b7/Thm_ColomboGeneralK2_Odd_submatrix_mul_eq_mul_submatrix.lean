-- Prove2me | Theorems.hex_ec.hex_b7.Thm_ColomboGeneralK2_Odd_submatrix_mul_eq_mul_submatrix
-- name    : ColomboGeneralK2.Odd.submatrix_mul_eq_mul_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:38.200133+00:00
-- url     : https://prove2.me/theorems/ecb70122-b357-5572-a355-c59e6577c43d
-- title:
--   Odd: submatrix mul eq mul submatrix
-- statement:
--   Taking selected rows and columns commutes with the matrix product, with
--   the full intermediate finite ordinal retained.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L23-L30
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L23-L30

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.submatrix_mul_eq_mul_submatrix
    {r n c k : Nat} (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin c) ℝ)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c) :
    (B * C).submatrix rows cols =
      (B.submatrix rows id) * (C.submatrix id cols) := by sorry
