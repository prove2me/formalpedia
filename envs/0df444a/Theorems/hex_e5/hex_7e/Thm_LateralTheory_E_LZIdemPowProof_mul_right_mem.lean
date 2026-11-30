-- Prove2me | Theorems.hex_e5.hex_7e.Thm_LateralTheory_E_LZIdemPowProof_mul_right_mem
-- name    : LateralTheory.E.LZIdemPowProof.mul_right_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:08:02.782137+00:00
-- url     : https://prove2.me/theorems/e57ee1cd-8aa5-592a-9b92-e12c09c065d8
-- title:
--   LZIdem Pow Proof: mul right mem
-- statement:
--   The LZIdem Pow Proof construction uses the mul right mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MulRightMem.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MulRightMem.lean#L17-L19

import Definitions.hex_e5.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_NoetherianLocalChartOverlapFiniteComplement
import Definitions.hex_0c.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_MulRightMem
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
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemPowProof
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]

theorem LateralTheory.E.LZIdemPowProof.mul_right_mem (S : Subalgebra A K) (I : Ideal A) {s y : K} (hs : s ∈ S)
    (hy : y ∈ I • Subalgebra.toSubmodule S) : y * s ∈ I • Subalgebra.toSubmodule S := by sorry
