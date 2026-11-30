-- Prove2me | Theorems.hex_eb.hex_ef.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_aeval_mem
-- name    : LateralTheory.E.LZIdemSumApproxYDDUPf.aeval_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:26:11.515894+00:00
-- url     : https://prove2.me/theorems/ebef98aa-ea08-4082-9b4d-0fd6445958b0
-- title:
--   LZIdem Sum Approx YDDUPf: aeval mem
-- statement:
--   The LZIdem Sum Approx YDDUPf construction uses the aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L70-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L70-L79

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
variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

theorem LateralTheory.E.LZIdemSumApproxYDDUPf.aeval_mem {A' : Type} [CommRing A'] [Algebra A' K] (φ : A' →+* A)
    (h : algebraMap A' K = (algebraMap A K).comp φ) (t : K) (q : A[X])
    (hq : ∀ n, q.coeff n ∈ Set.range φ) : aeval t q ∈ Algebra.adjoin A' {t} := by sorry
