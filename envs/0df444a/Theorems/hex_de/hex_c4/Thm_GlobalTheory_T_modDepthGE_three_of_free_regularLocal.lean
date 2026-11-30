-- Prove2me | Theorems.hex_de.hex_c4.Thm_GlobalTheory_T_modDepthGE_three_of_free_regularLocal
-- name    : GlobalTheory.T.modDepthGE_three_of_free_regularLocal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:32:31.698635+00:00
-- url     : https://prove2.me/theorems/dec47cd8-4adc-45d6-a5ef-1e547713891e
-- title:
--   T: mod Depth GE three of free regular Local
-- statement:
--   The T construction uses the mod Depth GE three of free regular Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGEThreeOfFreeRegularLocalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGEThreeOfFreeRegularLocalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEThreeOfFreeRegularLocal
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_c2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEThreeOfFreeRegularLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modDepthGE_three_of_free_regularLocal : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], 3 ≤ ringKrullDim R → ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M] [Nontrivial M], ReciprocityTheory.CA.ModDepthGE R M 3 := by sorry
