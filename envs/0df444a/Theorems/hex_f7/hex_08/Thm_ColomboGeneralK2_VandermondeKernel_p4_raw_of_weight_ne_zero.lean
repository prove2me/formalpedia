-- Prove2me | Theorems.hex_f7.hex_08.Thm_ColomboGeneralK2_VandermondeKernel_p4_raw_of_weight_ne_zero
-- name    : ColomboGeneralK2.VandermondeKernel.p4_raw_of_weight_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:06.449463+00:00
-- url     : https://prove2.me/theorems/f708ffaf-5b04-4e72-9cfc-884c0fee5e3c
-- title:
--   Vandermonde Kernel: p4 raw of weight ne zero
-- statement:
--   Concrete P4 reduction for arbitrary nonzero pair weights, stated with the
--   raw coefficient kernel.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L157-L167
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ColomboP4.lean#L157-L167

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.p4_raw_of_weight_ne_zero (m : Nat) (x : Fin (2 * m) → K)
    (w : Fin (m + 2) → K) (hw : ∀ t, w t ≠ 0) :
    ColomboGeneralK2.recursivePf m
        (ColomboGeneralK2.pullbackFinset (Xpair m x) w Finset.univ) =
      vandermondeProduct m x * (∏ t, w t) *
        ColomboGeneralK2.pfFour
          (ColomboGeneralK2.pullbackFinset (m := 2) (rawYpair m x)
            (fun t ↦ (w t)⁻¹) Finset.univ) := by sorry
