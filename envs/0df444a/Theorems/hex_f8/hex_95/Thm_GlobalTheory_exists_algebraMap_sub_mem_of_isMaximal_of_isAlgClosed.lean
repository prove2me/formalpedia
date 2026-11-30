-- Prove2me | Theorems.hex_f8.hex_95.Thm_GlobalTheory_exists_algebraMap_sub_mem_of_isMaximal_of_isAlgClosed
-- name    : GlobalTheory.exists_algebraMap_sub_mem_of_isMaximal_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:30.448373+00:00
-- url     : https://prove2.me/theorems/f895ccdd-32cd-4577-9c49-a286849d3d61
-- title:
--   Global Theory: exists algebra Map sub mem of is Maximal of is Alg Closed
-- statement:
--   The Global Theory construction uses the exists algebra Map sub mem of is Maximal of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed.lean#L6-L18

import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_88.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.exists_algebraMap_sub_mem_of_isMaximal_of_isAlgClosed (k B : Type) [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (P : Ideal B) [hP : P.IsMaximal] (b : B) :
    ∃ c : k, b - algebraMap k B c ∈ P := by sorry
