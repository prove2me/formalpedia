-- Prove2me | Theorems.hex_f1.hex_0c.Thm_GlobalTheory_imForm_sum_sum
-- name    : GlobalTheory.imForm_sum_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:49.589199+00:00
-- url     : https://prove2.me/theorems/f10c7261-412b-49f0-904d-16a728617573
-- title:
--   Global Theory: im Form sum sum
-- statement:
--   The Global Theory construction uses the im Form sum sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtGramOfImFormConst.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtGramOfImFormConst.lean#L24-L33

import Mathlib
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtGramOfImFormConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped ContDiff
noncomputable section
open GlobalTheory

theorem GlobalTheory.imForm_sum_sum {g : ℕ} {ι : Type*} [Fintype ι] (H : Matrix (Fin g) (Fin g) ℂ)
    (c d : ι → ℝ) (x : ι → Fin g → ℂ) :
    imForm H (∑ s, c s • x s) (∑ s, d s • x s) =
      ∑ s, ∑ s', c s * d s' * imForm H (x s) (x s') := by sorry
