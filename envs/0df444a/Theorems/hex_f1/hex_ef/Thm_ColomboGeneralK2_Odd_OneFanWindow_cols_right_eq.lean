-- Prove2me | Theorems.hex_f1.hex_ef.Thm_ColomboGeneralK2_Odd_OneFanWindow_cols_right_eq
-- name    : ColomboGeneralK2.Odd.OneFanWindow.cols_right_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:04.297582+00:00
-- url     : https://prove2.me/theorems/f1ef208c-1b9e-59f6-9af7-6c55950fc402
-- title:
--   One Fan Window: cols right eq
-- statement:
--   The selected right column is the corresponding natural right column.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L82-L93
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L82-L93

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.cols_right_eq (W : OneFanWindow D) (hside : W.side = .right)
    (t : Fin W.q) :
    W.cols t = twoFanColumnEquiv m (Sum.inr ⟨W.c + (t : Nat), by
      have := W.cq_le
      have := t.isLt
      omega⟩) := by sorry
