-- Prove2me | Theorems.hex_db.hex_97.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_sgn_erase_of_gt
-- name    : GlobalTheory.TorsionForm.Pullback.Tensorial.sgn_erase_of_gt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:23.80548+00:00
-- url     : https://prove2.me/theorems/db976fe9-0c8f-4295-95c2-52ab383cc5ab
-- title:
--   Tensorial: sgn erase of gt
-- statement:
--   The Tensorial construction uses the sgn erase of gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L24-L29

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial

theorem GlobalTheory.TorsionForm.Pullback.Tensorial.sgn_erase_of_gt {m : ℕ} {i j : Fin m} (S : Finset (Fin m)) (h : i < j) :
    sgn i (S.erase j) = sgn i S := by sorry
