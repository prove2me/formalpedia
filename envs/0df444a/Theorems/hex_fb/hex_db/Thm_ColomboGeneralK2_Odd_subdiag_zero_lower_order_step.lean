-- Prove2me | Theorems.hex_fb.hex_db.Thm_ColomboGeneralK2_Odd_subdiag_zero_lower_order_step
-- name    : ColomboGeneralK2.Odd.subdiag_zero_lower_order_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:34.63281+00:00
-- url     : https://prove2.me/theorems/fbdb0290-3700-585e-88df-b10128db1ac1
-- title:
--   Odd: subdiag zero lower order step
-- statement:
--   A selected southwest zero at an arbitrary cut closes the target from the
--   strictly lower-order induction hypothesis.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L848-L894
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L848-L894

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.subdiag_zero_lower_order_step
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (t : Fin (n + 1))
    (hzero : A (rows t.succ) (cols t.castSucc) = 0)
    (hLower : ∀ l : Nat, l < n + 2 →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols) :
    0 < matrixMinor A rows cols := by sorry
