-- Prove2me | Theorems.hex_ed.hex_3c.Thm_GlobalTheory_SumRefinement_sum_refine
-- name    : GlobalTheory.SumRefinement.sum_refine
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T06:09:03.682601+00:00
-- url     : https://prove2.me/theorems/ed3c63a6-203c-4a7d-81d4-1689e7a253c9
-- title:
--   Sum Refinement: sum refine
-- statement:
--   The Sum Refinement construction uses the sum refine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumRefine.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumRefine.lean#L18-L47

import Definitions.hex_c5.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Cint
import Definitions.hex_9e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumRefine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SumRefinement

theorem GlobalTheory.SumRefinement.sum_refine {W : Type} [AddCommGroup W] {A B C : AddSubgroup W} {φ : W → ℂ}
    (h : GlobalTheory.IdxInt.Fine A φ B) (hCB : C ≤ B) (hi : AddSubgroup.relIndex C B ≠ 0) :
    ∑ᶠ (c : W ⧸ C), φ (Quotient.out c) =
      (AddSubgroup.relIndex C B : ℂ) * ∑ᶠ (c : W ⧸ B), φ (Quotient.out c) := by sorry
