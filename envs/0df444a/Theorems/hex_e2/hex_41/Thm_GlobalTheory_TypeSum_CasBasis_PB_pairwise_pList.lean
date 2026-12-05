-- Prove2me | Theorems.hex_e2.hex_41.Thm_GlobalTheory_TypeSum_CasBasis_PB_pairwise_pList
-- name    : GlobalTheory.TypeSum.CasBasis.PB.pairwise_pList
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:09.367699+00:00
-- url     : https://prove2.me/theorems/e241cdce-166c-5b0e-a80e-ef95214fcf1e
-- title:
--   PB: pairwise p List
-- statement:
--   The PB construction uses the pairwise p List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceHermitianOrthonormalBasisMulEqIte.lean#L79-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceHermitianOrthonormalBasisMulEqIte.lean#L79-L87

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_45.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIte
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.PB
variable {n : ℕ}

theorem GlobalTheory.TypeSum.CasBasis.PB.pairwise_pList (ε : Fin n → Bool) : (pList ε).Pairwise fun X Y => B X Y = 0 := by sorry
