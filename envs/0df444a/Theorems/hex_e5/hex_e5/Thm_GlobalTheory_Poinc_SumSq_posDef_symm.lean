-- Prove2me | Theorems.hex_e5.hex_e5.Thm_GlobalTheory_Poinc_SumSq_posDef_symm
-- name    : GlobalTheory.Poinc.SumSq.posDef_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:12:50.521228+00:00
-- url     : https://prove2.me/theorems/e5e59299-b75e-5f72-b0c7-8f6d66165051
-- title:
--   Sum Sq: pos Def symm
-- statement:
--   The Sum Sq construction uses the pos Def symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulEqSumVecMulVecSpanningFamily.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulEqSumVecMulVecSpanningFamily.lean#L41-L43

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulEqSumVecMulVecSpanningFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.SumSq

theorem GlobalTheory.Poinc.SumSq.posDef_symm {n : Type*} {M : Matrix n n ℝ} (hM : M.PosDef) (i j : n) : M j i = M i j := by sorry
