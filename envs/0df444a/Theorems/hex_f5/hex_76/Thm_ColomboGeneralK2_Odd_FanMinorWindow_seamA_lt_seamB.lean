-- Prove2me | Theorems.hex_f5.hex_76.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamA_lt_seamB
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamA_lt_seamB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:22.577425+00:00
-- url     : https://prove2.me/theorems/f5762a64-7438-5721-ba0a-f8ebd169ae96
-- title:
--   Fan Minor Window: seam A lt seam B
-- statement:
--   Strict cross ordering of the early and late roots used by the
--   arbitrary-order sliding determinant.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L538-L554
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L538-L554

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamA_lt_seamB (W : FanMinorWindow D) (hq : W.q ≤ m - 1) :
    ∀ i j : Nat, i < j → j < W.q → W.seamA j < W.seamB i := by sorry
