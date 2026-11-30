-- Prove2me | Theorems.hex_f4.hex_a2.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_sum_wedge_wedge_symm
-- name    : GlobalTheory.TorsionForm.Pullback.Tensorial.sum_wedge_wedge_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:35.435804+00:00
-- url     : https://prove2.me/theorems/f4a2a005-0831-4856-be3f-f49e6c12883f
-- title:
--   Tensorial: sum wedge wedge symm
-- statement:
--   The Tensorial construction uses the sum wedge wedge symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L54-L70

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

theorem GlobalTheory.TorsionForm.Pullback.Tensorial.sum_wedge_wedge_symm {m n : ℕ} (e : Fin n → Fin m) (F : Fin n → Fin n → Ext m)
    (hF : ∀ i k, F i k = F k i) :
    ∑ k, wedge (e k) (∑ i, wedge (e i) (F i k)) = 0 := by sorry
