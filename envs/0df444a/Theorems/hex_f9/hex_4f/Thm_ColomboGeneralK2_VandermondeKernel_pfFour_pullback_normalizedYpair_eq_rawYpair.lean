-- Prove2me | Theorems.hex_f9.hex_4f.Thm_ColomboGeneralK2_VandermondeKernel_pfFour_pullback_normalizedYpair_eq_rawYpair
-- name    : ColomboGeneralK2.VandermondeKernel.pfFour_pullback_normalizedYpair_eq_rawYpair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:20:25.808135+00:00
-- url     : https://prove2.me/theorems/f94f4bd4-88cd-57d3-82b1-b597e303b2e8
-- title:
--   Vandermonde Kernel: pf Four pullback normalized Ypair eq raw Ypair
-- statement:
--   Every weighted four-row Pfaffian is unchanged when the coefficient-kernel
--   rows are normalized by the determinant-one high block.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L139-L153
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L139-L153

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.pfFour_pullback_normalizedYpair_eq_rawYpair (m : Nat)
    (x : Fin (2 * m) → K) (w : Fin (m + 2) → K) :
    ColomboGeneralK2.pfFour
        (ColomboGeneralK2.pullbackFinset (m := 2) (normalizedYpair m x) w
          Finset.univ) =
      ColomboGeneralK2.pfFour
        (ColomboGeneralK2.pullbackFinset (m := 2) (rawYpair m x) w
          Finset.univ) := by sorry
