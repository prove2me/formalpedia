-- Prove2me | Theorems.hex_f7.hex_4a.Thm_GlobalTheory_UnipKill_one_add_smul_vecMulVec_mulVec
-- name    : GlobalTheory.UnipKill.one_add_smul_vecMulVec_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:18:16.669557+00:00
-- url     : https://prove2.me/theorems/f74ab50a-c618-58e9-b9b2-5cc0fb466d6a
-- title:
--   Unip Kill: one add smul vec Mul Vec mul Vec
-- statement:
--   The Unip Kill construction uses the one add smul vec Mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L85-L90

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem GlobalTheory.UnipKill.one_add_smul_vecMulVec_mulVec (G : Matrix (Fin N) (Fin N) E) (u v x : Fin N → E) :
    (rk1 G u v).mulVec x = herm G x v • u := by sorry
