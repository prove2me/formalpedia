-- Prove2me | Theorems.hex_fc.hex_61.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_int_adj
-- name    : LateralTheory.E.LZIdemSumApproxYDDUPf.int_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:35.69823+00:00
-- url     : https://prove2.me/theorems/fc610952-d565-5aec-882a-b03f731e4e95
-- title:
--   LZIdem Sum Approx YDDUPf: int adj
-- statement:
--   The LZIdem Sum Approx YDDUPf construction uses the int adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L161-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L161-L166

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

theorem LateralTheory.E.LZIdemSumApproxYDDUPf.int_adj {A' K : Type} [CommRing A'] [Field K] [Algebra A' K] (R : Subalgebra A' K) (s : Set K)
    (hs : ∀ x ∈ s, IsIntegral R x) : ∀ x ∈ Algebra.adjoin A' s, IsIntegral R x := by sorry
