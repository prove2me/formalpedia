-- Prove2me | Theorems.hex_dc.hex_e6.Thm_ColomboGeneralK2_Odd_FanMinorWindow_br_diagonalSupported
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.br_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:48:31.675637+00:00
-- url     : https://prove2.me/theorems/dce6cb2c-9936-4743-86e4-c753d251d136
-- title:
--   Fan Minor Window: br diagonal Supported
-- statement:
--   The bottom-right neighbour remains diagonally supported.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanCondensationSupport.lean#L95-L112
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanCondensationSupport.lean#L95-L112

import Definitions.hex_42.hex_88.Def_ColomboGeneralK2_OddTwoFanWidthOne
import Definitions.hex_88.hex_7a.Def_ColomboGeneralK2_OddTwoFanWindowDJ
import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.br_diagonalSupported (W : FanMinorWindow D)
    (hell2 : 1 < W.ell) (hb : 0 < W.b)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (W.br (by omega)).fanRows (W.br (by omega)).fanCols := by sorry
