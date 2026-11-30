-- Prove2me | Theorems.hex_e7.hex_4b.Thm_GroundTheory_PAdicHodge_free_of_finite_of_noZeroSMulDivisors
-- name    : GroundTheory.PAdicHodge.free_of_finite_of_noZeroSMulDivisors
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:01.660703+00:00
-- url     : https://prove2.me/theorems/e74bc019-3596-52af-b107-0c9cb3cb6e7b
-- title:
--   PAdic Hodge: free of finite of no Zero SMul Divisors
-- statement:
--   The PAdic Hodge construction uses the free of finite of no Zero SMul Divisors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L118-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L118-L120

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
variable {M : Type*} [AddCommGroup M] [Module R M]

theorem GroundTheory.PAdicHodge.free_of_finite_of_noZeroSMulDivisors [Module.Finite R M] [NoZeroSMulDivisors R M] :
    Module.Free R M := by sorry
