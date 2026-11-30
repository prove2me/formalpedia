-- Prove2me | Theorems.hex_e7.hex_54.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamBlockRotate_sign
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamBlockRotate_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:18.358652+00:00
-- url     : https://prove2.me/theorems/e754c80f-8797-53ed-b8f5-02535221f5eb
-- title:
--   Fan Minor Window: seam Block Rotate sign
-- statement:
--   The sign of the block rotation, recorded in the real coefficient ring.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L433-L439
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L433-L439

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamBlockRotate_sign (W : FanMinorWindow D) :
    ((Equiv.Perm.sign W.seamBlockRotate : ℤˣ) : ℝ) =
      (-1 : ℝ) ^ ((W.q - 1) * W.ell) := by sorry
