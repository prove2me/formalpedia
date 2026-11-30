-- Prove2me | Theorems.hex_f9.hex_f4.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_of_supported_cross_zero_of_lower_order
-- name    : ColomboGeneralK2.Odd.matrixMinor_pos_of_supported_cross_zero_of_lower_order
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:48:39.661874+00:00
-- url     : https://prove2.me/theorems/f9f4c370-c152-53f4-b02f-f1201034e2df
-- title:
--   Odd: matrix Minor pos of supported cross zero of lower order
-- statement:
--   The same northeast-shadow branch packaged for the outer strong
--   induction.  The only recursive input ranges over strictly smaller orders;
--   it cannot be instantiated with the target order.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L186-L204
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L186-L204

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_pos_of_supported_cross_zero_of_lower_order
    {r c a b : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin ((a + 1) + (b + 1)) ↪o Fin r)
    (cols : Fin ((a + 1) + (b + 1)) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hcross : A
      (rows (Fin.castAdd (b + 1) (Fin.last a)))
      (cols (Fin.natAdd (a + 1) (0 : Fin (b + 1)))) = 0)
    (hIH : ∀ l : Nat, l < (a + 1) + (b + 1) →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols) :
    0 < matrixMinor A rows cols := by sorry
