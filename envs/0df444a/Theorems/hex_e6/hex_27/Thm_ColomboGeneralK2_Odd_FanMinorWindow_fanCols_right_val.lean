-- Prove2me | Theorems.hex_e6.hex_27.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanCols_right_val
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.fanCols_right_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:50.428247+00:00
-- url     : https://prove2.me/theorems/e627a8d2-1105-536e-950a-240b4e5d6cfd
-- title:
--   Fan Minor Window: fan Cols right val
-- statement:
--   Value formula on the right part of the selected columns.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L104-L108
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L104-L108

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.fanCols_right_val (W : FanMinorWindow D) (t : Fin W.b) :
    ((W.fanCols (Fin.natAdd W.ell t) : Fin (2 * m)) : Nat) =
      m + W.c + (t : Nat) := by sorry
