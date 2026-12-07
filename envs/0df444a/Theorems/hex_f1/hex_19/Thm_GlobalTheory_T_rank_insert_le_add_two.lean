-- Prove2me | Theorems.hex_f1.hex_19.Thm_GlobalTheory_T_rank_insert_le_add_two
-- name    : GlobalTheory.T.rank_insert_le_add_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:36:24.952736+00:00
-- url     : https://prove2.me/theorems/f119cae2-a879-5571-b8d1-d45d0d8c3bbb
-- title:
--   T: rank insert le add two
-- statement:
--   The T construction uses the rank insert le add two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankInsertLeAddTwoStatement.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankInsertLeAddTwoStatement.lean#L11-L13

import Mathlib
import Definitions.hex_ef.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankInsertLeAddTwo
import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_ac.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankInsertLeAddTwoStatement
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rank_insert_le_add_two : ∀ {R : Type} [Field R] {a b : ℕ} (Y : Matrix (Fin b) (Fin (a + b)) R) (r : Fin (a + (b + 2)) → R) (c : Fin b → R) (x : R),
    (insS Y r c x).rank ≤ Y.rank + 2 := by sorry
