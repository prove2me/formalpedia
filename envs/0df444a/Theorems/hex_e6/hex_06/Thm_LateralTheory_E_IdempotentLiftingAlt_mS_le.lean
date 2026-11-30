-- Prove2me | Theorems.hex_e6.hex_06.Thm_LateralTheory_E_IdempotentLiftingAlt_mS_le
-- name    : LateralTheory.E.IdempotentLiftingAlt.mS_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:23.783642+00:00
-- url     : https://prove2.me/theorems/e60676df-344f-5cab-a7a3-fee7052df1a6
-- title:
--   Idempotent Lifting Alt: m S le
-- statement:
--   The Idempotent Lifting Alt construction uses the m S le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApprox.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApprox.lean#L18-L20

import Definitions.hex_89.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineZero
import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing
open LateralTheory LateralTheory.E LateralTheory.E.IdempotentLiftingAlt
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]

theorem LateralTheory.E.IdempotentLiftingAlt.mS_le (S : Subalgebra A K) : mS S ≤ Subalgebra.toSubmodule S := by sorry
