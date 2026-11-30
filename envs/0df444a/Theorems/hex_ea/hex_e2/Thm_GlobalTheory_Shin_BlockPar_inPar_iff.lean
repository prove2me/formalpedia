-- Prove2me | Theorems.hex_ea.hex_e2.Thm_GlobalTheory_Shin_BlockPar_inPar_iff
-- name    : GlobalTheory.Shin.BlockPar.inPar_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:06:03.66484+00:00
-- url     : https://prove2.me/theorems/eae2010a-e3f2-4d2a-af00-7a0dbbf8bbb4
-- title:
--   Block Par: in Par iff
-- statement:
--   The Block Par construction uses the in Par iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockParabolicSubgroupLeviProjection.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockParabolicSubgroupLeviProjection.lean#L30-L43

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_19.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.BlockPar
variable {F : Type} [Field F] {a b : ℕ}

theorem GlobalTheory.Shin.BlockPar.inPar_iff (x : GL (Fin (a + b)) F) :
    InPar a x ↔ (sm (x : Matrix (Fin (a + b)) (Fin (a + b)) F)).toBlocks₂₁ = 0 := by sorry
