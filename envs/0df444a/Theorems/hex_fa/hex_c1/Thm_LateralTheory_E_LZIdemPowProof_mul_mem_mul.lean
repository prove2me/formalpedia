-- Prove2me | Theorems.hex_fa.hex_c1.Thm_LateralTheory_E_LZIdemPowProof_mul_mem_mul
-- name    : LateralTheory.E.LZIdemPowProof.mul_mem_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:08:09.161432+00:00
-- url     : https://prove2.me/theorems/fac15f9e-01f3-5909-9021-72417d95eb81
-- title:
--   LZIdem Pow Proof: mul mem mul
-- statement:
--   The LZIdem Pow Proof construction uses the mul mem mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MulRightMem.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MulRightMem.lean#L21-L27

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

theorem LateralTheory.E.LZIdemPowProof.mul_mem_mul (S : Subalgebra A K) (I J : Ideal A) {x y : K}
    (hx : x ∈ I • Subalgebra.toSubmodule S) (hy : y ∈ J • Subalgebra.toSubmodule S) :
    x * y ∈ (I * J) • Subalgebra.toSubmodule S := by sorry
