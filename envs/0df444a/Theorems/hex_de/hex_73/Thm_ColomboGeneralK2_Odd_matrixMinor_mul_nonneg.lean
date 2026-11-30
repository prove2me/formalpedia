-- Prove2me | Theorems.hex_de.hex_73.Thm_ColomboGeneralK2_Odd_matrixMinor_mul_nonneg
-- name    : ColomboGeneralK2.Odd.matrixMinor_mul_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:45.454134+00:00
-- url     : https://prove2.me/theorems/de7374ba-d5bd-5372-bb62-a248a42b5814
-- title:
--   Odd: matrix Minor mul nonneg
-- statement:
--   The arbitrary-size critical Cauchy--Binet bridge: if both factors have
--   nonnegative increasing minors, then every increasing minor of their product
--   is nonnegative.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L48-L57
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L48-L57

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_mul_nonneg
    {r n c k : Nat} (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin c) ℝ)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c) :
    0 ≤ matrixMinor (B * C) rows cols := by sorry
