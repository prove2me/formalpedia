-- Prove2me | Theorems.hex_dd.hex_55.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_LZIdemSumApprox_of
-- name    : LateralTheory.E.LZIdemSumApproxYDDUPf.LZIdemSumApprox_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:34.235347+00:00
-- url     : https://prove2.me/theorems/dd5554c5-47e5-5d76-887e-d15cf59dd1f0
-- title:
--   LZIdem Sum Approx YDDUPf: LZIdem Sum Approx of
-- statement:
--   The LZIdem Sum Approx YDDUPf construction uses the LZIdem Sum Approx of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L169-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L169-L357

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
import Definitions.hex_27.hex_39.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemSumApproxYDDUPf
open Classical

theorem LateralTheory.E.LZIdemSumApproxYDDUPf.LZIdemSumApprox_of : LateralTheory.E.IdempotentLiftingAlt.LZIdemSumApprox := by sorry
